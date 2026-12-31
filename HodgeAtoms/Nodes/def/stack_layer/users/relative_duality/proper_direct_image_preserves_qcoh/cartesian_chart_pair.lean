module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_of_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.affine_etale_object_is_scheme_etale_obj

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The section pair of the pullback chart `pullback g eV → Y` over the chart `eV : SV ⟶ T`
is cartesian: restriction along it is bijective on section pairs over every `W`. -/
theorem exists_sectionPair_cartesian_pullback {Y T SV : Scheme.{u}} (g : Y ⟶ T)
    {eV : SV ⟶ T} [Etale eV] :
    ∃ s : (sectionPairPresheaf (schemeStackMap g) (schemeEtaleObj T eV)
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).obj
        (op (schemeEtaleObj Y (pullback.fst g eV))),
      ∀ W : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor,
        Function.Bijective
          (fun a : W ⟶ schemeEtaleObj Y (pullback.fst g eV) =>
            (sectionPairPresheaf (schemeStackMap g) (schemeEtaleObj T eV)
              (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).map a.op s) := by
  haveI : Etale (pullback.fst g eV) := inferInstance
  have hBvV : (schemeEtaleObj T eV).v =
      HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map eV).hom := rfl
  have hBvU : (schemeEtaleObj Y (pullback.fst g eV)).v =
      HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (pullback.fst g eV)).hom := rfl
  have hηeq : Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (pullback.snd g eV)).hom)
        (schemeEtaleObj T eV).v =
      Pseudofunctor.StrongTrans.vcomp (schemeEtaleObj Y (pullback.fst g eV)).v
        (schemeStackMap g) := by
    rw [hBvV, hBvU]
    refine strongTrans_eq_of_pt (P := yoneda.obj T) (fun B x => ?_)
    change (pt (yoneda.obj (pullback g eV)) x ≫ pullback.snd g eV) ≫ eV =
      (pt (yoneda.obj (pullback g eV)) x ≫ pullback.fst g eV) ≫ g
    rw [Category.assoc, Category.assoc, pullback.condition]
  let s : (sectionPairPresheaf (schemeStackMap g) (schemeEtaleObj T eV)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).obj
      (op (schemeEtaleObj Y (pullback.fst g eV))) :=
    ⟨AlgSpace.ofScheme.map (pullback.snd g eV), eqToIso hηeq⟩
  refine ⟨s, sectionPair_cartesian_of_pointwise (schemeStackMap g)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)
    (schemeEtaleObj T eV) (schemeEtaleObj Y (pullback.fst g eV)) s ?_⟩
  intro W τ B x
  obtain ⟨τ1, τ2⟩ := τ
  let a : B.unop ⟶ Y :=
    pt (yoneda.obj Y) ((W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)))
  let b : B.unop ⟶ SV := τ1.hom.app B x
  have key : b ≫ eV = a ≫ g := by
    have h := hom_eq (yoneda.obj T)
      ((τ2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
    exact h
  let q : B.unop ⟶ pullback g eV := pullback.lift a b key.symm
  have hα : (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) =
      ((schemeEtaleObj Y (pullback.fst g eV)).v.app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk q)) := by
    have h1 : (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) =
        ULift.up (Discrete.mk a) := rfl
    have h2 : ((schemeEtaleObj Y (pullback.fst g eV)).v.app ⟨B⟩).toFunctor.obj
        (ULift.up (Discrete.mk q)) =
        ULift.up (Discrete.mk (q ≫ pullback.fst g eV)) := by
      rw [hBvU]
      rfl
    rw [h1, h2]
    exact congrArg (fun y => ULift.up (Discrete.mk y))
      (pullback.lift_fst a b key.symm).symm
  refine ⟨⟨q, eqToIso hα⟩, ⟨?_, ?_⟩, ?_⟩
  · change q ≫ pullback.snd g eV = b
    exact pullback.lift_snd a b key.symm
  · have hsub : ∀ (M N : (schemeStack T).toSchPseudofunctor.obj ⟨B⟩),
        Subsingleton (M ⟶ N) := by
      intro M N
      exact inferInstanceAs (Subsingleton
        ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
    exact (hsub _ _).elim _ _
  · rintro ⟨q', α'⟩ ⟨h1', -⟩
    have hq'snd : q' ≫ pullback.snd g eV = b := h1'
    have hq'fst : q' ≫ pullback.fst g eV = a := by
      have h := hom_eq (yoneda.obj Y) α'.hom
      exact h.symm
    have hq : q' = q :=
      pullback.hom_ext (hq'fst.trans (pullback.lift_fst a b key.symm).symm)
        (hq'snd.trans (pullback.lift_snd a b key.symm).symm)
    subst hq
    have hsub : ∀ (M N : (schemeStack Y).toSchPseudofunctor.obj ⟨B⟩),
        Subsingleton (M ⟶ N) := by
      intro M N
      exact inferInstanceAs (Subsingleton
        ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
    congr 1
    apply Iso.ext
    exact (hsub _ _).elim _ _

end HodgeAtoms.Stack
