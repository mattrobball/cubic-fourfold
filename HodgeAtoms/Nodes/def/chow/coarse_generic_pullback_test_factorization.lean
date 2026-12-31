module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_initiality_pullback_open
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.categoryStruct
attribute [local instance] CategoryTheory.uliftCategory

open IntegralSubstack

universe u

/-- Coarse factorization on scheme tests for
`stack_coarse_generic_pullback_purely_inseparable_descent`: with `Y = W ×_M V'`,
`p = (schemeStackMap (D.ι ≫ aQ)).vcomp t`, `H = Y ×_W D`, if `u : D → A` and
`k : Y → A` satisfy `fst ≫ k = snd ≫ u` on `H`, then `k` factors through the
second projection `Y → V'` by a morphism `φ : V' → A` of algebraic spaces, and
for every scheme `T` and compatible morphisms `a : T → D`, `b : T → V'` (that
is, `a ≫ D.ι ≫ ψ = b ≫ V'.ι`), the `A`-point of `u(a)` equals the `A`-point
`φ(b)`. No cover or field hypothesis enters. -/
@[blueprint "coarse_generic_pullback_test_factorization"]
theorem coarseGenericPullback_testFactorization_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let α : yoneda.obj U ⟶ c.1.left.obj :=
      homOfStrongTrans (t.vcomp c.2.1.left)
    ∀ (Q : Scheme.{u}) (aQ : Q ⟶ U) (ψ : Q ⟶ V),
      IsPullback (yoneda.map ψ) (yoneda.map aQ) c.2.2.2.1 α →
      ∀ (D : Q.Opens) (VV : V.Opens) (A : AlgSpace.{u})
        (uHom : StackInGroupoids.Hom (schemeStack D) (ofAlgSpace A))
        (kHom : StackInGroupoids.Hom
          (twoFibreProductStack c.2.1.left
            ((schemeStackMap VV.ι).vcomp (ofPresheafHom c.2.2.2.1)))
          (ofAlgSpace A)),
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} c.2.1.left
            ((schemeStackMap VV.ι).vcomp (ofPresheafHom c.2.2.2.1)))
          ((schemeStackMap (D.ι ≫ aQ)).vcomp t)).vcomp kHom =
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} c.2.1.left
              ((schemeStackMap VV.ι).vcomp (ofPresheafHom c.2.2.2.1)))
            ((schemeStackMap (D.ι ≫ aQ)).vcomp t)).vcomp uHom →
        ∃ φ : AlgSpace.ofScheme.obj VV ⟶ A,
          ∀ (T : Scheme.{u}) (a : T ⟶ D) (b : T ⟶ VV),
            a ≫ D.ι ≫ ψ = b ≫ VV.ι →
            pt A.obj ((uHom.app ⟨op T⟩).toFunctor.obj
              (⟨⟨a⟩⟩ : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩)) =
              φ.hom.app (op T) b := by
  classical
  dsimp only
  intro Q aQ ψ hpb D VV A uHom kHom hcomp
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let e : yoneda.obj V ⟶ c.1.left.obj := c.2.2.2.1
  let π := c.2.1.left
  let α : yoneda.obj U ⟶ c.1.left.obj := homOfStrongTrans (t.vcomp π)
  let kOpen : AlgSpace.ofScheme.obj VV ⟶ c.1.left :=
    ObjectProperty.homMk (yoneda.map VV.ι ≫ e)
  have he : (@IsOpenImmersion).presheaf e := c.2.2.2.2.2.2.2.2.2.1
  have hι : (@IsOpenImmersion).presheaf (yoneda.map VV.ι) :=
    MorphismProperty.relative_map inferInstance
  have hkOpen : (@IsOpenImmersion).presheaf kOpen.hom :=
    MorphismProperty.comp_mem _ _ _ hι he
  have heVV : (schemeStackMap VV.ι).vcomp
        (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1) =
      ofPresheafHom kOpen.hom := by
    rw [schemeStackMap_def]
    exact (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj VV)
      (B := AlgSpace.ofScheme.obj V) (C := c.1.left) (yoneda.map VV.ι) e).symm
  have hinit : ∀ (C : AlgSpace.{u})
      (f : StackInGroupoids.Hom
        (twoFibreProductStack (selectedCoarseDenseAffineOpen X W).2.1.left
          ((schemeStackMap VV.ι).vcomp
            (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1)))
        (ofAlgSpace C)),
      ∃! φ : AlgSpace.ofScheme.obj VV ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (selectedCoarseDenseAffineOpen X W).2.1.left
            ((schemeStackMap VV.ι).vcomp
              (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1))).vcomp
            (ofPresheafHom φ.hom)) f) := by
    erw [heVV]
    exact coarseInitiality_pullback_open (X := W.W.toStackOver X)
      c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 π c.2.2.2.2.2.2.2.1 kOpen hkOpen
  obtain ⟨φ, ⟨mφ⟩, -⟩ := hinit A kHom
  refine ⟨φ, ?_⟩
  intro T a b hcompat
  let p : StackInGroupoids.Hom (schemeStack D) W.W.toStack :=
    (schemeStackMap (D.ι ≫ aQ)).vcomp t
  let wa := (p.app ⟨op T⟩).toFunctor.obj
    (⟨⟨a⟩⟩ : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩)
  let vb := (⟨⟨b⟩⟩ : (schemeStack VV).toSchPseudofunctor.obj ⟨op T⟩)
  have hsm : ((schemeStackMap (D.ι ≫ aQ)).app ⟨op T⟩).toFunctor.obj
      (⟨⟨a⟩⟩ : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩) =
      (⟨⟨a ≫ D.ι ≫ aQ⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) := by
    have h := schemeStackMap_app_obj_point (D.ι ≫ aQ) (b := op T) a
    rw [← Category.assoc] at h
    exact h
  have hwa : wa = (t.app ⟨op T⟩).toFunctor.obj
      (⟨⟨a ≫ D.ι ≫ aQ⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) :=
    congrArg ((t.app ⟨op T⟩).toFunctor.obj) hsm
  have hM1 : Pseudofunctor.ofPresheaf.objEquiv (P := c.1.left.obj) (op T)
      ((π.app ⟨op T⟩).toFunctor.obj wa) = e.app (op T) (b ≫ VV.ι) := by
    have stepwa : ((π.app ⟨op T⟩).toFunctor.obj wa) =
        (((t.vcomp π).app ⟨op T⟩).toFunctor.obj
          (⟨⟨a ≫ D.ι ≫ aQ⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩)) :=
      congrArg ((π.app ⟨op T⟩).toFunctor.obj) hwa
    have step1 : Pseudofunctor.ofPresheaf.objEquiv (P := c.1.left.obj) (op T)
        ((π.app ⟨op T⟩).toFunctor.obj wa) = α.app (op T) (a ≫ D.ι ≫ aQ) := by
      rw [stepwa]
      exact (homOfStrongTrans_app (t.vcomp π) (op T) (a ≫ D.ι ≫ aQ)).symm
    have step2 : α.app (op T) (a ≫ D.ι ≫ aQ) = e.app (op T) (b ≫ VV.ι) := by
      have hw := types_congr_hom (NatTrans.congr_app hpb.w (op T)) (a ≫ D.ι)
      change e.app (op T) ((a ≫ D.ι) ≫ ψ) = α.app (op T) ((a ≫ D.ι) ≫ aQ) at hw
      rw [Category.assoc a D.ι ψ, Category.assoc a D.ι aQ, hcompat] at hw
      exact hw.symm
    exact step1.trans step2
  have hM2 : Pseudofunctor.ofPresheaf.objEquiv (P := c.1.left.obj) (op T)
      ((((schemeStackMap VV.ι).vcomp
        (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1)).app
          ⟨op T⟩).toFunctor.obj vb) = e.app (op T) (b ≫ VV.ι) := by
    have hsm2 : ((schemeStackMap VV.ι).app ⟨op T⟩).toFunctor.obj vb =
        (⟨⟨b ≫ VV.ι⟩⟩ : (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩) :=
      schemeStackMap_app_obj_point VV.ι (b := op T) b
    show Pseudofunctor.ofPresheaf.objEquiv (P := c.1.left.obj) (op T)
      (((ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1).app
        ⟨op T⟩).toFunctor.obj
        (((schemeStackMap VV.ι).app ⟨op T⟩).toFunctor.obj vb)) = _
    rw [hsm2]
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
  let isoM := Pseudofunctor.ofPresheaf.isoMk (P := c.1.left.obj) (X := op T)
    (hM1.trans hM2.symm)
  let ya : (twoFibreProductStack (selectedCoarseDenseAffineOpen X W).2.1.left
      ((schemeStackMap VV.ι).vcomp
        (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1))).toSchPseudofunctor.obj
        ⟨op T⟩ :=
    ⟨wa, vb, isoM⟩
  let ω : (twoFibreProductStack
      (TauCeti.Stack.twoFiberProduct.fst (selectedCoarseDenseAffineOpen X W).2.1.left
        ((schemeStackMap VV.ι).vcomp
          (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1))) p).toSchPseudofunctor.obj
        ⟨op T⟩ :=
    ⟨ya, ⟨⟨a⟩⟩, Iso.refl wa⟩
  have hcompT := congrArg (fun η => ((η.app ⟨op T⟩).toFunctor.obj ω)) hcomp
  have hpt1 : pt A.obj ((uHom.app ⟨op T⟩).toFunctor.obj
      (⟨⟨a⟩⟩ : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩)) =
      pt A.obj ((kHom.app ⟨op T⟩).toFunctor.obj ya) :=
    congrArg (pt A.obj) hcompT.symm
  have hmod := hom_eq A.obj ((mφ.app ⟨op T⟩).toNatTrans.app ya)
  have hφpt : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (selectedCoarseDenseAffineOpen X W).2.1.left
      ((schemeStackMap VV.ι).vcomp
        (ofPresheafHom (selectedCoarseDenseAffineOpen X W).2.2.2.1))).vcomp
        (ofPresheafHom φ.hom)).app ⟨op T⟩).toFunctor.obj ya) =
      φ.hom.app (op T) b := by
    show pt A.obj (((ofPresheafHom φ.hom).app ⟨op T⟩).toFunctor.obj vb) = _
    show Pseudofunctor.ofPresheaf.objEquiv (P := A.obj) (op T)
      (((ofPresheafHom φ.hom).app ⟨op T⟩).toFunctor.obj vb) = _
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
  exact hpt1.trans (hmod.symm.trans hφpt)

end HodgeAtoms.Stack
