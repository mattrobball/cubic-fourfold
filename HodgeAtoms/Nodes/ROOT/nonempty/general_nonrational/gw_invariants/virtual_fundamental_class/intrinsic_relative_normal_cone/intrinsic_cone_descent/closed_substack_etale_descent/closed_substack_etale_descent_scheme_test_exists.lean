module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g

set_option maxRecDepth 2048 in
@[blueprint "closed_substack_etale_descent_scheme_test_exists"]
theorem closedSubstack_etale_descent_scheme_test_exists {Z : StackInGroupoids.{u}} :
    let inclusion : ∀ {W : StackInGroupoids.{u}} (D : ClosedSubstack W),
        D.toStack.toSchPseudofunctor ⟶ W.toSchPseudofunctor := fun {W} D ↦
      let P : W.toSchPseudofunctor.ObjectProperty := D.objects
      letI : P.IsClosedUnderMapObj := D.isClosedUnderMapObj
      P.ι
    ∀ (D : ClosedSubstack Z) (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor ⟶ Z.toSchPseudofunctor),
      ∃ J : T.IdealSheafData,
        ∃ e : Bicategory.Equivalence
            (schemeStack J.subscheme).toSchPseudofunctor
            (TauCeti.Stack.twoFiberProduct (inclusion D) t),
          Nonempty (e.hom ≫ snd[inclusion D, t] ≅
            HodgeAtoms.schemeStackMap J.subschemeι) := by
  intro inclusion D T t
  let _inst : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
  obtain ⟨R, hR⟩ := D.isClosedImmersion.exists_spaceRep T t
  let U := hR.rep.pullback (𝟙 (yoneda.obj T))
  let u : U ⟶ T := hR.rep.snd (𝟙 (yoneda.obj T))
  have hu : AlgebraicGeometry.IsClosedImmersion u := hR.property_snd _
  have _inst2 : AlgebraicGeometry.IsClosedImmersion u := hu
  let J : T.IdealSheafData := u.ker
  have hker : Scheme.Hom.ker J.subschemeι = Scheme.Hom.ker u := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
  let a : U ⟶ J.subscheme :=
    AlgebraicGeometry.IsClosedImmersion.lift J.subschemeι u hker.le
  have ha : a ≫ J.subschemeι = u :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac J.subschemeι u hker.le
  have _inst3 : IsIso a := AlgebraicGeometry.IsClosedImmersion.isIso_lift J.subschemeι u hker
  have hsq := hR.rep.isPullback (𝟙 (yoneda.obj T))
  have _inst4 : IsIso (hR.rep.fst (𝟙 (yoneda.obj T))) := hsq.isIso_fst_of_isIso
  let θ : yoneda.obj J.subscheme ≅ R.space :=
    yoneda.mapIso (asIso a).symm ≪≫ asIso (hR.rep.fst (𝟙 (yoneda.obj T)))
  have hθ : θ.hom ≫ R.toBase = yoneda.map J.subschemeι := by
    have hw : hR.rep.fst (𝟙 (yoneda.obj T)) ≫ R.toBase = yoneda.map u := by
      have := hsq.w
      simpa using this
    have hau : inv a ≫ u = J.subschemeι := by
      rw [← ha]
      simp
    calc θ.hom ≫ R.toBase
        = yoneda.map (inv a) ≫ (hR.rep.fst (𝟙 (yoneda.obj T)) ≫ R.toBase) := by
          simp [θ]
      _ = yoneda.map (inv a) ≫ yoneda.map u := by rw [hw]
      _ = yoneda.map (inv a ≫ u) := by rw [yoneda.map_comp]
      _ = yoneda.map J.subschemeι := by rw [hau]
  let eθ : Bicategory.Equivalence
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj J.subscheme))
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
    CategoryTheory.Bicategory.Equivalence.mkOfAdjointifyCounit
      (f := HodgeAtoms.Stack.ofPresheafHom θ.hom) (g := HodgeAtoms.Stack.ofPresheafHom θ.inv)
      ((CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} (yoneda.obj J.subscheme)).symm ≪≫
        eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom θ.hom_inv_id.symm) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} θ.hom θ.inv)
      ((CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} θ.inv θ.hom).symm ≪≫
        eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom θ.inv_hom_id) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} R.space)
  let e := eθ.trans R.bicategoricalEquivalence
  refine ⟨J, e, ⟨?_⟩⟩
  have h1 : e.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (inclusion D) t ≅
        HodgeAtoms.Stack.ofPresheafHom (θ.hom ≫ R.toBase) := by
    have hAssoc : (HodgeAtoms.Stack.ofPresheafHom θ.hom ≫
        R.bicategoricalEquivalence.hom) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} D.objects.ι t ≅
        HodgeAtoms.Stack.ofPresheafHom θ.hom ≫
          (R.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} D.objects.ι t) := α_ _ _ _
    have hcomp : CategoryStruct.comp (obj := SchPseudofunctor.{u})
        (HodgeAtoms.Stack.ofPresheafHom θ.hom)
        (HodgeAtoms.Stack.ofPresheafHom R.toBase) ≅
          HodgeAtoms.Stack.ofPresheafHom (θ.hom ≫ R.toBase) :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp θ.hom R.toBase).symm
    exact hAssoc ≪≫
      Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom θ.hom)
        R.bicategoricalEquivalenceToBase ≪≫ hcomp
  exact h1 ≪≫ eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hθ)

end HodgeAtoms.IntrinsicConeDescent
