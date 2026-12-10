import Mathlib

open scoped BigOperators symmDiff ComplexOrder Kronecker MatrixOrder

abbrev BalancedHypercubeRendezvous.Vertex (d : ℕ) := Finset (Fin d)

abbrev BalancedHypercubeRendezvous.Output (d t : ℕ) :=
  {A : Finset (Fin d) // A.card = t}

open BalancedHypercubeRendezvous

def BalancedHypercubeRendezvous.Wins {d t : ℕ}
    (σ τ : Vertex d) (A B : Output d t) : Prop :=
  Disjoint A.val B.val ∧ A.val ∪ B.val = σ ∆ τ

abbrev BalancedHypercubeRendezvous.Correlation (d t : ℕ) :=
  Vertex d → Vertex d → Output d t → Output d t → ℝ

def BalancedHypercubeRendezvous.Promised (d t : ℕ) (σ τ : Vertex d) : Prop :=
  (σ ∆ τ).card = 2 * t

noncomputable def BalancedHypercubeRendezvous.Inputs (d t : ℕ) : Finset (Vertex d × Vertex d) := by
  classical
  exact Finset.univ.filter (fun p => Promised d t p.1 p.2)

noncomputable def BalancedHypercubeRendezvous.value {d t : ℕ} (P : Correlation d t) : ℝ := by
  classical
  exact (∑ p ∈ Inputs d t, ∑ A, ∑ B, if Wins p.1 p.2 A B then P p.1 p.2 A B else 0) /
    ((Inputs d t).card : ℝ)

structure BalancedHypercubeRendezvous.QStrategy (d t : ℕ) (α : Type*) (β : Type*)
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] where
  ρ : Matrix (α × β) (α × β) ℂ
  rho_psd : ρ.PosSemidef
  rho_trace : Matrix.trace ρ = 1
  E : Vertex d → Output d t → Matrix α α ℂ
  F : Vertex d → Output d t → Matrix β β ℂ
  E_psd : ∀ σ A, (E σ A).PosSemidef
  F_psd : ∀ τ B, (F τ B).PosSemidef
  E_sum : ∀ σ, (∑ A, E σ A) = 1
  F_sum : ∀ τ, (∑ B, F τ B) = 1

noncomputable def BalancedHypercubeRendezvous.QStrategy.prob {d t : ℕ} {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : QStrategy d t α β) : Correlation d t := fun σ τ A B =>
  (Matrix.trace (S.ρ * Matrix.kronecker (S.E σ A) (S.F τ B))).re

def BalancedHypercubeRendezvous.IsQuantum {d t : ℕ} (P : Correlation d t) : Prop :=
  ∃ (α β : Type) (fα : Fintype α) (fβ : Fintype β)
      (dα : DecidableEq α) (dβ : DecidableEq β),
    letI : Fintype α := fα
    letI : Fintype β := fβ
    letI : DecidableEq α := dα
    letI : DecidableEq β := dβ
    ∃ S : QStrategy d t α β, S.prob = P

def BalancedHypercubeRendezvous.IsNS {d t : ℕ} (P : Correlation d t) : Prop :=
  (∀ σ τ A B, 0 ≤ P σ τ A B) ∧ (∀ σ τ, (∑ A, ∑ B, P σ τ A B) = 1) ∧
  (∀ σ τ τ' A, (∑ B, P σ τ A B) = ∑ B, P σ τ' A B) ∧
  (∀ σ σ' τ B, (∑ A, P σ τ A B) = ∑ A, P σ' τ A B)

def BalancedHypercubeRendezvous.QValues (d t : ℕ) : Set ℝ :=
  {r | ∃ P : Correlation d t, IsQuantum P ∧ value P = r}

def BalancedHypercubeRendezvous.NSValues (d t : ℕ) : Set ℝ :=
  {r | ∃ P : Correlation d t, IsNS P ∧ value P = r}

noncomputable def BalancedHypercubeRendezvous.omegaQ (d t : ℕ) : ℝ :=
  sSup (QValues d t)

noncomputable def BalancedHypercubeRendezvous.omegaNS (d t : ℕ) : ℝ :=
  sSup (NSValues d t)

def wishpool_target_prop : Prop :=
  ∀ t d : ℕ, 2 ≤ t → 2 * t < d →
    BalancedHypercubeRendezvous.omegaQ d t < BalancedHypercubeRendezvous.omegaNS d t
