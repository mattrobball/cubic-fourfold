module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.whole_fiber_of_restriction_representable
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartFppfDescent
import StacksFrontier.AlgebraicGeometry.Spaces.LocallyQuasiFiniteOverFieldRepresentable
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Properties
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `F` be an algebraic space (TauCeti's sense, a presheaf of sets on all schemes) over the
spectrum of a field `K` through `q : F ⟶ h_{Spec K}`, with an étale presentation `π` whose
composite morphism of schemes `π.U ⟶ Spec K` is locally of finite type and locally
quasi-finite. Then `F` is represented over `Spec K` by a scheme locally of finite type over `K`.
-/
@[blueprint "def.stack_layer.users.dm_realization.lqf_space_over_field_scheme"]
theorem exists_scheme_of_etalePresentation_locallyQuasiFinite_to_field
    (K : Type u) [Field K] (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj (Spec (CommRingCat.of K))) (π : EtalePresentation F)
    (hlft : LocallyOfFiniteType (yoneda.preimage (π.a ≫ q)))
    (hlqf : LocallyQuasiFinite (yoneda.preimage (π.a ≫ q))) :
    ∃ (G : Scheme.{u}) (f : G ⟶ Spec (CommRingCat.of K)) (e : yoneda.obj G ≅ F),
      e.hom ≫ q = yoneda.map f ∧ LocallyOfFiniteType f := by
  classical
  let S : Scheme.{u} := Spec (CommRingCat.of K)
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing.{u} ({S, π.U} : Set Scheme.{u})
  have hS : B.Contains S := hB S (by simp)
  have hπ : B.Contains π.U := hB π.U (by simp)
  -- the terminal object of the big fppf site of `S`
  let Kt : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))
  have hT : IsTerminal Kt := Over.mkIdTerminal
  let g : (StacksBridge.spaceRestriction B S hS F q).toFunctor ⟶ yoneda.obj Kt :=
    { app := fun Y => ↾fun _ => hT.from Y.unop
      naturality := fun _ _ _ => by ext; exact hT.hom_ext _ _ }
  -- a chart of the restriction, with the same scheme and the same map to `S`
  obtain ⟨V, x, e, he, hP⟩ :=
    StacksBridge.exists_chart_spaceRestriction B S hS F q π hπ
  have hEt := hP @Etale π.isEtaleAtlas.etale
  have hSurj := hP @Surjective π.isEtaleAtlas.surjective
  have hpre : yonedaEquiv (π.a ≫ q) = yoneda.preimage (π.a ≫ q) := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
  have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (hT.from V) =
      e.hom ≫ yoneda.preimage (π.a ≫ q) := by
    rw [← hpre, he]
    have hw := congrArg B.inclusion.map (Over.w (hT.from V))
    change B.inclusion.map (hT.from V).left = _
    simpa [Kt] using hw
  have hlqfSite : Stacks.AlgebraicGeometry.Space.IsLocallyQuasiFinite B S hS g := by
    refine Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_of_surjectiveChart B S hS _
      Stacks.AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFiniteType_inf_locallyQuasiFinite
      ⟨V, Kt, yonedaEquiv.symm x, yoneda.map (𝟙 Kt), hT.from V, hEt,
        Stacks.AlgebraicGeometry.Space.presheaf_yoneda_map_id_etale B S hS Kt, hSurj, ?_, ?_⟩
    · ext Y y
      exact hT.hom_ext _ _
    · rw [hmap]
      exact ⟨inferInstance, inferInstance⟩
  have hRep : (StacksBridge.spaceRestriction B S hS F q).toFunctor.IsRepresentable :=
    Stacks.AlgebraicGeometry.Space.isRepresentable_of_isLocallyQuasiFinite_to_field B S hS (k := K) (K := Kt)
      (Iso.refl _) (StacksBridge.isAlgebraicSpace_spaceRestriction B S hS F hF q π hπ) g
      hlqfSite
  obtain ⟨D, r, e', he'⟩ :=
    wholeFiber_exists_of_isRepresentable_restriction K F hF q B hS π hπ hRep
  -- the chart transported to `D` is étale and surjective
  let φ : π.U ⟶ D := yoneda.preimage (π.a ≫ e'.inv)
  have hsq : IsPullback (𝟙 (yoneda.obj π.U)) (yoneda.map φ) π.a e'.hom := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    simp [φ]
  have hφEt : Etale φ := π.isEtaleAtlas.etale.property e'.hom _ φ hsq
  have hφSurj : Surjective φ := π.isEtaleAtlas.surjective.property e'.hom _ φ hsq
  have hcomp : φ ≫ r = yoneda.preimage (π.a ≫ q) := by
    apply yoneda.map_injective
    simp [φ, ← he']
  refine ⟨D, r, e', he', ?_⟩
  exact Stacks.AlgebraicGeometry.locallyOfFiniteType_of_comp_surjective_etale φ r hφSurj hφEt (by rw [hcomp]; exact hlft)

end HodgeAtoms.Stack
