module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
import StacksFrontier.AlgebraicGeometry.RelativeDifferentialStalkMap.Specialization
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RepresentedFirstChernCap

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
namespace HodgeAtoms.Stack

theorem newMarkingLine_span_iso {T : Scheme.{0}} {M N : T.Modules} (e : M ≅ N)
    (p : T) (U : T.Opens) (hp : p ∈ U) (s : Γ(M, U)) :
    (∀ x : M.presheaf.stalk p, ∃ a : T.presheaf.stalk p,
      a • M.presheaf.germ U p hp s = x) ↔
    (∀ x : N.presheaf.stalk p, ∃ a : T.presheaf.stalk p,
      a • N.presheaf.germ U p hp (e.hom.app U s) = x) := by
  let E := Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap e.hom p
  have hE : Function.Bijective E :=
    Stacks.AlgebraicGeometry.Scheme.Modules.Hom.bijective_stalkMap e p
  have hg (a : T.presheaf.stalk p) : E (a • M.presheaf.germ U p hp s) =
      a • N.presheaf.germ U p hp (e.hom.app U s) := by
    unfold E
    rw [Stacks.AlgebraicGeometry.Scheme.Modules.Hom.stalkMap_smul]
    exact congrArg (a • ·) (TopCat.Presheaf.stalkFunctor_map_germ_apply U p hp e.hom.mapPresheaf s)
  constructor
  · intro h x
    obtain ⟨m, rfl⟩ := hE.2 x
    obtain ⟨a, rfl⟩ := h m
    exact ⟨a, (hg a).symm⟩
  · intro h x
    obtain ⟨a, ha⟩ := h (E x)
    exact ⟨a, hE.1 ((hg a).trans ha)⟩

theorem newMarkingLine_pullback_generator {X T : Scheme.{0}} (σ : X ⟶ T)
    (N : T.Modules) (p : X) (L : T.Opens) (hz : σ p ∈ L) (s : Γ(N, L))
    (hs : ∀ x : N.presheaf.stalk (σ p), ∃ a : T.presheaf.stalk (σ p),
      a • N.presheaf.germ L (σ p) hz s = x)
    (M : InvertibleSheaf X) (e : (Scheme.Modules.pullback σ).obj N ≅ M.obj) :
    let := M.2
    p ∈ M.obj.nonvanishingLocus (e.hom.app _ (σ.pullbackSections N L s)) := by
  have : SheafOfModules.isInvertible X M.obj := M.2
  have hp : p ∈ σ ⁻¹ᵁ L := hz
  apply (mem_nonvanishingLocus_iff_of_mem hp).mpr
  apply (Submodule.span_singleton_eq_top_iff _ _).mpr
  apply (newMarkingLine_span_iso e p _ hp (σ.pullbackSections N L s)).mp
  let := (σ.stalkMap p).hom.toAlgebra
  let E := Stacks.AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv σ N p
  let m := N.presheaf.germ L (σ p) hz s
  have hg : E (((Scheme.Modules.pullback σ).obj N).presheaf.germ _ p hp
      (σ.pullbackSections N L s)) = (1 : X.presheaf.stalk p) ⊗ₜ[T.presheaf.stalk (σ p)] m := by
    rw [Scheme.Hom.pullbackSections_apply]
    exact Stacks.AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv_germ σ N p L hz s
  intro x
  suffices ∀ v : TensorProduct (T.presheaf.stalk (σ p)) (X.presheaf.stalk p)
      (N.presheaf.stalk (σ p)), ∃ a : X.presheaf.stalk p,
        a • ((1 : X.presheaf.stalk p) ⊗ₜ[T.presheaf.stalk (σ p)] m) = v by
    obtain ⟨a, ha⟩ := this (E x)
    exact ⟨a, E.injective ((E.map_smul a _).trans ((congrArg (a • ·) hg).trans ha))⟩
  have baseChange (R S P : Type) [CommRing R] [CommRing S] [Algebra R S]
      [AddCommGroup P] [Module R P] (g : P) (gen : ∀ n : P, ∃ a : R, a • g = n) :
      ∀ v : S ⊗[R] P, ∃ a : S, a • ((1 : S) ⊗ₜ[R] g) = v := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul r n =>
      obtain ⟨a, rfl⟩ := gen n
      exact ⟨a • r, by rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]⟩
    | add u v hu hv =>
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      exact ⟨a+b, add_smul _ _ _⟩
  exact baseChange (T.presheaf.stalk (σ p)) (X.presheaf.stalk p)
    (N.presheaf.stalk (σ p)) m hs

theorem newMarkingLine_span_dh {X T : Scheme.{0}} (π : T ⟶ X)
    (z : T) (L : T.Opens) (hz : z ∈ L) (h : Γ(T, L))
    (hd : letI := (π.stalkMap z).hom.toAlgebra
          ∀ s : T.presheaf.stalk z, ∃ c : T.presheaf.stalk z,
            KaehlerDifferential.D (X.presheaf.stalk (π z)) _ s =
            c • KaehlerDifferential.D (X.presheaf.stalk (π z)) _
              (T.presheaf.germ L z hz h)) :
    ∀ x : (gwCotangentΩ π).presheaf.stalk z, ∃ a : T.presheaf.stalk z,
      a • (gwCotangentΩ π).presheaf.germ L z hz ((gwUniversalDerivation π).d h) = x := by
  classical
  let e : gwCotangentΩ π ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π :=
    ⟨gwToRelativeDifferentials π, ofRelativeDifferentials π,
     gwToRelativeDifferentials_comp_ofRelativeDifferentials π,
     ofRelativeDifferentials_comp_gwToRelativeDifferentials π⟩
  apply (newMarkingLine_span_iso e z L hz ((gwUniversalDerivation π).d h)).mpr
  have he : e.hom.app L ((gwUniversalDerivation π).d h) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π).d h :=
    PresheafOfModulesOfCommRing.Derivation.congr_d
      (gwUniversalDerivation_postcomp_gwToRelativeDifferentials π) h
  rw [he]
  let := (π.stalkMap z).hom.toAlgebra
  let R := X.presheaf.stalk (π z)
  let S := T.presheaf.stalk z
  let E := Stacks.RelativeDifferentialStalkMap.relativeDifferentialsStalkKaehlerEquivₗ π z
  have hs : Submodule.span S {KaehlerDifferential.D R S (T.presheaf.germ L z hz h)} = ⊤ := by
    apply top_unique
    rw [← KaehlerDifferential.span_range_derivation R S, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    obtain ⟨c, hc⟩ := hd s
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  intro x
  obtain ⟨a, ha⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hs (E x)
  have hg := Stacks.RelativeDifferentialStalkMap.relativeDifferentialsStalkKaehlerEquivₗ_germ_d π z L hz h
  exact ⟨a, E.injective ((E.map_smul a _).trans ((congrArg (a • ·) hg).trans ha))⟩

end HodgeAtoms.Stack
