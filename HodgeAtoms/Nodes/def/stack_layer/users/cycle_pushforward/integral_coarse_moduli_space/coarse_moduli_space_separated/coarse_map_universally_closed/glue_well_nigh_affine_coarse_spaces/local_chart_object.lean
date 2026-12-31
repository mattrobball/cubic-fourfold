module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_chart_object_coproduct_descent
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- After an étale surjective base change, an object of `X` lying over `g_i(u_i)` comes from
`W_i` with image `u_i`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_chart_object"]
theorem glue_wellNighAffine_coarseSpaces_localChartObject (X : StackInGroupoids.{u})
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hLift : ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (J : Type u) (U : J → Scheme.{u}) (idx : J → I) (φ : ∀ j, U j ⟶ T),
        (∀ j, Etale (φ j)) ∧
        (∀ t : T, ∃ j, ∃ p : U j, φ j p = t) ∧
        (∀ j, ∃ z : (W (idx j)).toSchPseudofunctor.obj ⟨op (U j)⟩,
          Nonempty (((f (idx j)).app ⟨op (U j)⟩).toFunctor.obj z ≅
            (X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj x)))
    (U : I → Scheme.{u})
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (M' : AlgSpace.{u})
    (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M')
    (hGlue : ∀ (i j : I) (T : Scheme.{u}) (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩)
      (uⱼ : T ⟶ U j),
      (g i).hom.app (op T) (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) =
          (g j).hom.app (op T) uⱼ ↔
        ∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ)
    (π' : StackInGroupoids.Hom X (ofAlgSpace M'))
    (hcomm : ∀ i,
      let gSt : StackInGroupoids.Hom (schemeStack (U i)) (ofAlgSpace M') :=
        HodgeAtoms.Stack.ofPresheafHom (g i).hom
      letI : Category (StackInGroupoids.Hom (W i) (ofAlgSpace M')) :=
        Pseudofunctor.StrongTrans.homCategory
      Nonempty ((f i).vcomp π' ≅ (w i).vcomp gSt)) :
    ∀ (i : I) (L : Scheme.{u}) (y : X.toSchPseudofunctor.obj ⟨op L⟩) (uᵢ : L ⟶ U i),
      pt M'.obj ((π'.app ⟨op L⟩).toFunctor.obj y) = (g i).hom.app (op L) uᵢ →
      ∃ (V : Scheme.{u}) (p : V ⟶ L) (_ : Etale p) (_ : Surjective p)
        (z : (W i).toSchPseudofunctor.obj ⟨op V⟩),
        Nonempty (((f i).app ⟨op V⟩).toFunctor.obj z ≅
            (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y) ∧
          pt (yoneda.obj (U i)) (((w i).app ⟨op V⟩).toFunctor.obj z) = p ≫ uᵢ := by
  classical
  intro i L y uᵢ hpt
  obtain ⟨J, V, idx, φ, hEtale, hSurjective, hObjects⟩ := hLift L y
  have hLocal : ∀ j, ∃ z : (W i).toSchPseudofunctor.obj ⟨op (V j)⟩,
      Nonempty (((f i).app ⟨op (V j)⟩).toFunctor.obj z ≅
        (X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj y) ∧
        pt (yoneda.obj (U i)) (((w i).app ⟨op (V j)⟩).toFunctor.obj z) = φ j ≫ uᵢ := by
    intro j
    obtain ⟨z, e⟩ := hObjects j
    obtain ⟨e⟩ := e
    have hptV :
        (g (idx j)).hom.app (op (V j))
            (pt (yoneda.obj (U (idx j))) (((w (idx j)).app ⟨op (V j)⟩).toFunctor.obj z)) =
          (g i).hom.app (op (V j)) (φ j ≫ uᵢ) := by
      let gSt : StackInGroupoids.Hom (schemeStack (U (idx j))) (ofAlgSpace M') :=
        HodgeAtoms.Stack.ofPresheafHom (g (idx j)).hom
      let _homCategory : Category
          (StackInGroupoids.Hom (W (idx j)) (ofAlgSpace M')) :=
        Pseudofunctor.StrongTrans.homCategory
      obtain ⟨hcommIso⟩ := hcomm (idx j)
      have hmod := hcommIso.hom.as.app ⟨op (V j)⟩
      have hcommPoint :
          pt M'.obj (((π'.app ⟨op (V j)⟩).toFunctor.obj
            (((f (idx j)).app ⟨op (V j)⟩).toFunctor.obj z))) =
          (g (idx j)).hom.app (op (V j))
            (pt (yoneda.obj (U (idx j))) (((w (idx j)).app ⟨op (V j)⟩).toFunctor.obj z)) := by
        calc
          _ = pt M'.obj (((gSt.app ⟨op (V j)⟩).toFunctor.obj
              (((w (idx j)).app ⟨op (V j)⟩).toFunctor.obj z))) :=
            hom_eq M'.obj (hmod.toNatTrans.app z)
          _ = _ := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
            (g (idx j)).hom (((w (idx j)).app ⟨op (V j)⟩).toFunctor.obj z)
      have hLiftPoint :
          pt M'.obj (((π'.app ⟨op (V j)⟩).toFunctor.obj
            (((f (idx j)).app ⟨op (V j)⟩).toFunctor.obj z))) =
          pt M'.obj (((π'.app ⟨op (V j)⟩).toFunctor.obj
            ((X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj y))) := by
        exact hom_eq M'.obj ((π'.app ⟨op (V j)⟩).toFunctor.map e.hom)
      have hNatPoint :
          pt M'.obj (((π'.app ⟨op (V j)⟩).toFunctor.obj
            ((X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj y))) =
          pt M'.obj (((ofAlgSpace M').toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj
            (((π'.app ⟨op L⟩).toFunctor.obj y))) := by
        exact hom_eq M'.obj
          ((π'.naturality (φ j).op.toLoc).hom.toNatTrans.app y)
      have hMapPoint :
          pt M'.obj (((ofAlgSpace M').toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj
            (((π'.app ⟨op L⟩).toFunctor.obj y))) =
          (AlgSpace.toPresheaf.obj M').map (φ j).op
            (pt M'.obj (((π'.app ⟨op L⟩).toFunctor.obj y))) := by
        exact pt_map (AlgSpace.toPresheaf.obj M') (φ j)
          (((π'.app ⟨op L⟩).toFunctor.obj y))
      calc
        (g (idx j)).hom.app (op (V j))
            (pt (yoneda.obj (U (idx j))) (((w (idx j)).app ⟨op (V j)⟩).toFunctor.obj z)) =
          pt M'.obj (((π'.app ⟨op (V j)⟩).toFunctor.obj
            (((f (idx j)).app ⟨op (V j)⟩).toFunctor.obj z))) := hcommPoint.symm
        _ = pt M'.obj (((π'.app ⟨op (V j)⟩).toFunctor.obj
            ((X.toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj y))) := hLiftPoint
        _ = pt M'.obj (((ofAlgSpace M').toSchPseudofunctor.map (φ j).op.toLoc).toFunctor.obj
            (((π'.app ⟨op L⟩).toFunctor.obj y))) := hNatPoint
        _ = (AlgSpace.toPresheaf.obj M').map (φ j).op
            (pt M'.obj (((π'.app ⟨op L⟩).toFunctor.obj y))) := hMapPoint
        _ = (AlgSpace.toPresheaf.obj M').map (φ j).op ((g i).hom.app (op L) uᵢ) :=
          congrArg ((AlgSpace.toPresheaf.obj M').map (φ j).op) hpt
        _ = (g i).hom.app (op (V j)) (φ j ≫ uᵢ) := by
          exact (congrArg (fun τ => τ.hom uᵢ) ((g i).hom.naturality (φ j).op)).symm
    obtain ⟨zᵢ, eᵢ, hᵢ⟩ := (hGlue (idx j) i (V j) z (φ j ≫ uᵢ)).mp hptV
    exact ⟨zᵢ, ⟨eᵢ.symm.trans e⟩, hᵢ⟩
  choose z e hPoint using hLocal
  exact glue_wellNighAffine_coarseSpaces_localChartObject_coproductDescent
    X W f U w i L y uᵢ V φ hEtale hSurjective z e hPoint

end HodgeAtoms.Stack
