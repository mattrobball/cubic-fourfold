module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_closure
public import Mathlib.RingTheory.RingHom.Flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_chart
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import TauCeti.AlgebraicGeometry.Pullback.Carrier

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- Interchanging the coordinates preserves flatness of a node chart. -/
theorem bigJFixed_flip_chart {R B : Type} [CommRing R] [CommRing B]
    (φ : NodeAlgebra R 0 →+* B) (h : φ.Flat) :
    ∃ ψ : NodeAlgebra R 0 →+* B, ψ.Flat ∧ ψ (coord 0 0) = φ (coord 0 1) ∧
      ψ (coord 0 1) = φ (coord 0 0) := by
  let e := TauCeti.NodeAlgebra.lift (0 : R) (coord (0 : R) 1) (coord (0 : R) 0)
    (by rw [mul_comm, coord_zero_mul_coord_one])
  have inv : e.comp e = AlgHom.id R _ := by
    apply TauCeti.NodeAlgebra.hom_ext <;> simp [e]
  have bij : Function.Bijective e.toRingHom := Function.Involutive.bijective fun z =>
    DFunLike.congr_fun inv z
  exact ⟨φ.comp e.toRingHom, (RingHom.Flat.of_bijective bij).comp h,
    by simp [e], by simp [e]⟩

/-- In a cartesian node chart, the section has the origin ideal and its
complement is the union of the two principal opens. -/
theorem bigJFixed_origin_chart {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (ρ : B →ₐ[R] R) {S C : Scheme.{0}} (σ : S ⟶ C) [IsClosedImmersion σ]
    (f : Spec (.of B) ⟶ C) [Flat f] (g : Spec (.of R) ⟶ S)
    (h : IsPullback g (Spec.map (CommRingCat.ofHom ρ.toRingHom)) σ f)
    (x y : B) (hk : RingHom.ker ρ.toRingHom = Ideal.span {x} ⊔ Ideal.span {y}) :
    σ.ker.comap f = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {x} ⊔ Ideal.span {y})))).ker ∧
    f ⁻¹' (Set.range σ)ᶜ = Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away x)))) ∪
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away y)))) := by
  constructor
  · rw [← σ.ker_eq_comap_of_isPullback_of_flat h]
    simp only [Stacks.AlgebraicGeometry.Scheme.ker_SpecMap, CommRingCat.hom_ofHom, hk, Ideal.mk_ker]
  · rw [Set.preimage_compl, ← Scheme.Pullback.range_fst_of_isPullback h.flip]
    change (Set.range (PrimeSpectrum.comap ρ.toRingHom))ᶜ =
      Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away x))) ∪
      Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away y)))
    have sur : Function.Surjective ρ.toRingHom := fun z => ⟨algebraMap R B z, ρ.commutes z⟩
    rw [range_comap_of_surjective _ _ sur, hk, PrimeSpectrum.zeroLocus_sup, Set.compl_inter,
      PrimeSpectrum.localization_away_comap_range (Localization.Away x) x,
      PrimeSpectrum.localization_away_comap_range (Localization.Away y) y]
    ext p
    change ¬ Ideal.span {x} ≤ p.asIdeal ∨ ¬ Ideal.span {y} ≤ p.asIdeal ↔
      x ∉ p.asIdeal ∨ y ∉ p.asIdeal
    rw [Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]

/-- On an unoriented split local chart meeting both closures, one orientation
identifies the labelled opens with the punctured branches. -/
theorem bigJFixed_cut_interfaces {R B : Type} [CommRing R] [IsLocalRing R]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra R B]
    (ρ : B →ₐ[R] R) {S C : Scheme.{0}} (σ : S ⟶ C) [IsClosedImmersion σ]
    (f : Spec (.of B) ⟶ C) [Flat f] (g : Spec (.of R) ⟶ S)
    (h : IsPullback g (Spec.map (CommRingCat.ofHom ρ.toRingHom)) σ f)
    (φ : NodeAlgebra R 0 →+* B) (hf : φ.Flat)
    (hk : RingHom.ker ρ.toRingHom =
      Ideal.span {φ (coord 0 0)} ⊔ Ideal.span {φ (coord 0 1)})
    (U V : C.Opens) [QuasiCompact U.ι] [QuasiCompact V.ι] (hd : Disjoint (U : Set C) V)
    (cov : (U : Set C) ∪ V = (Set.range σ)ᶜ)
    (p : Spec (.of B)) (hu : f p ∈ closure (U : Set C)) (hv : f p ∈ closure (V : Set C)) :
    ∃ ψ : NodeAlgebra R 0 →+* B, ψ.Flat ∧
      let x := ψ (coord 0 0)
      let y := ψ (coord 0 1)
      f ⁻¹' Set.range U.ι = Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away x)))) ∧
      f ⁻¹' Set.range V.ι = Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away y)))) ∧
      σ.ker.comap f = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {x} ⊔ Ideal.span {y})))).ker := by
  have hits (W : C.Opens) [QuasiCompact W.ι] (hw : f p ∈ closure (W : Set C)) :
      (f ⁻¹' (W : Set C)).Nonempty := by
    have hm : p ∈ ((W.ι.ker.comap f).support : Set (Spec (.of B))) := by
      rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
        Scheme.Hom.support_ker, W.range_ι]
      exact hw
    rw [← W.ι.ker_eq_comap_of_isPullback_of_flat (IsPullback.of_hasPullback W.ι f),
      Scheme.Hom.support_ker, Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback W.ι f).flip,
      W.range_ι] at hm
    exact Set.nonempty_of_mem (mem_closure_iff.mp hm Set.univ isOpen_univ (Set.mem_univ p)).choose_spec.2
  let D (x : B) := Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away x))))
  have orient (ψ : NodeAlgebra R 0 →+* B) (hp : ψ.Flat)
      (he : RingHom.ker ρ.toRingHom =
        Ideal.span {ψ (coord 0 0)} ⊔ Ideal.span {ψ (coord 0 1)})
      (hit : (D (ψ (coord 0 0)) ∩ f ⁻¹' (U : Set C)).Nonempty) :
      (f ⁻¹' Set.range U.ι = D (ψ (coord 0 0)) ∧ f ⁻¹' Set.range V.ι = D (ψ (coord 0 1))) := by
    let := ψ.toAlgebra
    have : Module.Flat (NodeAlgebra R 0) B := RingHom.flat_algebraMap_iff.mp hp
    have eq : f ⁻¹' ((U : Set C) ∪ V) = D (ψ (coord 0 0)) ∪ D (ψ (coord 0 1)) := by
      rw [cov]; exact (bigJFixed_origin_chart ρ σ f g h _ _ he).2
    apply bigJFixed_branch_labels ρ f U V hd he eq hit
    have con : _root_.IsConnected (D (ψ (coord 0 0))) := by
      change _root_.IsConnected (Set.range (PrimeSpectrum.comap
        (algebraMap B (Localization.Away (ψ (coord 0 0))))))
      rw [PrimeSpectrum.localization_away_comap_range _ (ψ (coord 0 0))]
      exact bigJFixed_punctured_chart ρ 0 he
    have sub := con.2.subset_left_of_subset_union (U.isOpen.preimage f.continuous)
      (V.isOpen.preimage f.continuous) (hd.preimage f) (by rw [← Set.preimage_union, eq]; exact Set.subset_union_left) hit
    obtain ⟨b,hb⟩ := hits V hv
    have mem := (Set.ext_iff.mp eq b).mp (.inr hb)
    exact ⟨b, mem.resolve_left (fun e => Set.disjoint_left.mp (hd.preimage f) (sub e) hb), hb⟩
  obtain ⟨a, ha⟩ := hits U hu
  obtain ⟨e, d⟩ := bigJFixed_origin_chart ρ σ f g h _ _ hk
  rw [← cov] at d
  rcases (Set.ext_iff.mp d a).mp (.inl ha) with l|r
  · exact ⟨φ,hf,(orient φ hf hk ⟨a,l,ha⟩).1,(orient φ hf hk ⟨a,l,ha⟩).2,e⟩
  · obtain ⟨ψ,hp,h₀,h₁⟩ := bigJFixed_flip_chart φ hf
    have he : RingHom.ker ρ.toRingHom =
        Ideal.span {ψ (coord 0 0)} ⊔ Ideal.span {ψ (coord 0 1)} := by rw [h₀,h₁,hk,sup_comm]
    obtain ⟨u,v⟩ := orient ψ hp he (by rw [h₀]; exact ⟨a,r,ha⟩)
    exact ⟨ψ,hp,u,v,(bigJFixed_origin_chart ρ σ f g h _ _ he).1⟩

end HodgeAtoms
