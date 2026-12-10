-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Quantum.Entanglement.HypercubeRendezvousQuantumGap

open BalancedHypercubeRendezvous
open D5.S3.Quantum.Entanglement

private theorem hypercubeRendezvousIsQuantum_iff {d t : ℕ} (P : Correlation d t) :
    IsQuantum P ↔ HypercubeRendezvousQuantumGap.IsQuantum P := by
  constructor
  · rintro ⟨α, β, fα, fβ, dα, dβ, S, hS⟩
    refine ⟨α, β, fα, fβ, dα, dβ,
      ⟨S.ρ, S.rho_psd, S.rho_trace, S.E, S.F, S.E_psd, S.F_psd, S.E_sum, S.F_sum⟩, ?_⟩
    simpa only [QStrategy.prob, HypercubeRendezvousQuantumGap.QStrategy.prob] using hS
  · rintro ⟨α, β, fα, fβ, dα, dβ, S, hS⟩
    refine ⟨α, β, fα, fβ, dα, dβ,
      ⟨S.ρ, S.rho_psd, S.rho_trace, S.E, S.F, S.E_psd, S.F_psd, S.E_sum, S.F_sum⟩, ?_⟩
    simpa only [QStrategy.prob, HypercubeRendezvousQuantumGap.QStrategy.prob] using hS

private theorem hypercubeRendezvousOmegaQ_eq (d t : ℕ) :
    omegaQ d t = HypercubeRendezvousQuantumGap.omegaQ d t := by
  unfold omegaQ HypercubeRendezvousQuantumGap.omegaQ
  apply congrArg sSup
  apply Set.ext
  intro r
  change (∃ P : Correlation d t, IsQuantum P ∧ value P = r) ↔
    (∃ P : Correlation d t, HypercubeRendezvousQuantumGap.IsQuantum P ∧ value P = r)
  simp only [hypercubeRendezvousIsQuantum_iff]

theorem wishpool_solution : wishpool_target_prop := by
  intro t d ht hd
  change omegaQ d t < HypercubeRendezvousQuantumGap.omegaNS d t
  rw [hypercubeRendezvousOmegaQ_eq]
  exact HypercubeRendezvousQuantumGap.result t d ht hd
