module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_projection_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- A fibrewise equivalence from the two-fibre product of the classifying maps to a scheme W over the first base respecting the first projection up to isomorphism gives an overlap chart on W preserving both projections strictly. -/
theorem overlap_chart_from_first {t : ℕ} {v d : ℤ} (a c : EdidinGrahamStablePair (K := K) t v d)
    (W : Over a.pair.quotient.left)
    (L : TauCeti.Stack.twoFiberProduct.{u + 1, u} a.classifying.left c.classifying.left ⟶
      (schemeStack W.left).toSchPseudofunctor)
    (he : ∀ V, (L.app V).toFunctor.IsEquivalence)
    (hf : Nonempty (L ≫ schemeStackMap W.hom ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.classifying.left c.classifying.left)) :
    ∃ O : StablePairOverlap a c, O.W = (Over.map a.pair.quotient.hom).obj W := by
  classical
  obtain ⟨giso⟩ := hf
  let W' : Over S := (Over.map a.pair.quotient.hom).obj W
  let Y : StackOver S :=
    StackOver.mk (schemeStack W.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map W'.hom))
  let X : StackOver S := StackOver.twoFibreProduct a.classifying c.classifying
  let fstC := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.classifying.left c.classifying.left
  let sndC := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.classifying.left c.classifying.left
  let fst : W' ⟶ a.pair.quotient := Over.homMk W.hom (by simp [W'])
  have hpt_ofPresheaf : ∀ {V U : Scheme.{u}} (φ : V ⟶ U) {T0 : Scheme.{u}}
      (y : (schemeStack V).toSchPseudofunctor.obj ⟨op T0⟩),
      pt (yoneda.obj U)
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ)).app ⟨op T0⟩).toFunctor.obj y) =
        pt (yoneda.obj V) y ≫ φ := by
    intro V U φ T0 y
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op T0) _ =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) (op T0) y ≫ φ
    rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    rfl
  have hpt_schemeStackMap : ∀ {V U : Scheme.{u}} (φ : V ⟶ U) {T0 : Scheme.{u}}
      (y : (schemeStack V).toSchPseudofunctor.obj ⟨op T0⟩),
      pt (yoneda.obj U)
        (((HodgeAtoms.schemeStackMap φ).app ⟨op T0⟩).toFunctor.obj y) =
        pt (yoneda.obj V) y ≫ φ := by
    intro V U φ T0 y
    rw [HodgeAtoms.schemeStackMap_def]
    exact hpt_ofPresheaf φ y
  have hstr_ofAlgSpace_scheme : ∀ {Q U : Scheme.{u}} (q : Q ⟶ U) {T0 : Scheme.{u}}
      (x : (schemeStack Q).toSchPseudofunctor.obj ⟨op T0⟩),
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map q))).str x =
        pt (yoneda.obj Q) x ≫ q := by
    intro Q U q T0 x
    rw [StackOver.ofAlgSpace_str]
    simp only [Over.mk_hom]
    rw [AlgSpace.ofScheme_map_hom]
    rfl
  have hstr_target : ∀ {T0 : Scheme.{u}}
      (y : (schemeStack W.left).toSchPseudofunctor.obj ⟨op T0⟩),
      Y.str y = pt (yoneda.obj W.left) y ≫ W'.hom := by
    intro T0 y
    exact hpt_ofPresheaf W'.hom y
  have hstr_source : ∀ (T0 : Scheme.{u})
      (x : X.X.toSchPseudofunctor.obj ⟨op T0⟩),
      X.str x = pt (yoneda.obj a.pair.quotient.left)
        (fstC.app ⟨op T0⟩ |>.toFunctor.obj x) ≫ a.pair.quotient.hom := by
    intro T0 x
    rw [← StackOver.Hom.str_app
      (StackOver.twoFibreProductFst a.classifying c.classifying) T0 x]
    exact hstr_ofAlgSpace_scheme a.pair.quotient.hom _
  have hLfst0 : L ≫ schemeStackMap W.hom = fstC := by
    apply strongTrans_eq_of_pt
    intro T0 x
    exact hom_eq (yoneda.obj a.pair.quotient.left)
      ((Pseudofunctor.StrongTrans.isoApp giso ⟨op T0⟩).hom.toNatTrans.app x)
  have hL : ∀ (T0 : Scheme.{u})
      (x : X.X.toSchPseudofunctor.obj (.mk (op T0))),
      Y.str ((L.app (.mk (op T0))).toFunctor.obj x) = X.str x := by
    intro T0 x
    have hpt : pt (yoneda.obj W.left) ((L.app ⟨op T0⟩).toFunctor.obj x) ≫ W.hom =
        pt (yoneda.obj a.pair.quotient.left)
          (fstC.app ⟨op T0⟩ |>.toFunctor.obj x) := by
      have h := congrArg (fun F =>
        pt (yoneda.obj a.pair.quotient.left) ((F.app ⟨op T0⟩).toFunctor.obj x)) hLfst0
      have h' : pt (yoneda.obj a.pair.quotient.left)
          (((schemeStackMap W.hom).app ⟨op T0⟩).toFunctor.obj
            ((L.app ⟨op T0⟩).toFunctor.obj x)) =
          pt (yoneda.obj a.pair.quotient.left)
            (fstC.app ⟨op T0⟩ |>.toFunctor.obj x) := by
        simpa only [Pseudofunctor.StrongTrans.comp_app,
          CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj] using h
      rwa [hpt_schemeStackMap W.hom ((L.app ⟨op T0⟩).toFunctor.obj x)] at h'
    rw [hstr_target, hstr_source T0 x,
      show W'.hom = W.hom ≫ a.pair.quotient.hom by simp [W']]
    rw [← Category.assoc, hpt]
  let chart : StackOver.Hom X Y := StackOver.Hom.mk' L hL
  have hfib : chart.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff chart.left).2 fun T0 => he (.mk (op T0))
  obtain ⟨inv, _, ⟨η_inv_left⟩, ⟨η_left_inv⟩⟩ :=
    StackOver.exists_inverse_of_isFiberwiseEquiv chart hfib
  let sndOver : StackOver.Hom X
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map c.pair.quotient.hom))) :=
    StackOver.twoFibreProductSnd a.classifying c.classifying
  obtain ⟨f0, hf0⟩ := HodgeAtoms.Stack.exists_schemeStackMap_eq_vcomp
    (X := X.X)
    (show StackInGroupoids.Hom X.X (schemeStack c.pair.quotient.left) from sndOver.left)
    (show StackInGroupoids.Hom (schemeStack W.left) X.X from inv.left)
  have hf0' : schemeStackMap f0 = inv.left ≫ sndOver.left := hf0
  let idPt : (schemeStack W.left).toSchPseudofunctor.obj ⟨op W.left⟩ := ⟨⟨𝟙 W.left⟩⟩
  let z : X.X.toSchPseudofunctor.obj ⟨op W.left⟩ :=
    (inv.left.app ⟨op W.left⟩).toFunctor.obj idPt
  let qobj : (schemeStack c.pair.quotient.left).toSchPseudofunctor.obj ⟨op W.left⟩ :=
    (sndOver.left.app ⟨op W.left⟩).toFunctor.obj z
  have hpt_id : pt (yoneda.obj W.left) idPt = 𝟙 W.left := rfl
  have hpt_eval : pt (yoneda.obj c.pair.quotient.left)
      (((schemeStackMap f0).app ⟨op W.left⟩).toFunctor.obj idPt) =
      pt (yoneda.obj c.pair.quotient.left) qobj := by
    have h := congrArg (fun F =>
      pt (yoneda.obj c.pair.quotient.left) ((F.app ⟨op W.left⟩).toFunctor.obj idPt)) hf0'
    have hv : pt (yoneda.obj c.pair.quotient.left)
        (((inv.left ≫ sndOver.left).app ⟨op W.left⟩).toFunctor.obj idPt) =
        pt (yoneda.obj c.pair.quotient.left) qobj := by
      rfl
    exact h.trans hv
  have hpt_q : pt (yoneda.obj c.pair.quotient.left) qobj = f0 := by
    have h1 := hpt_schemeStackMap f0 idPt
    rw [hpt_id, Category.id_comp] at h1
    exact hpt_eval.symm.trans h1
  have hYstr : Y.str idPt = W'.hom := by
    have h := hstr_target idPt
    rw [hpt_id, Category.id_comp] at h
    exact h
  have hcompat : f0 ≫ c.pair.quotient.hom = W'.hom := by
    rw [← hpt_q]
    calc pt (yoneda.obj c.pair.quotient.left) qobj ≫ c.pair.quotient.hom
        = (StackOver.ofAlgSpace (Over.mk
            (AlgSpace.ofScheme.map c.pair.quotient.hom))).str qobj :=
          (hstr_ofAlgSpace_scheme c.pair.quotient.hom qobj).symm
      _ = X.str z := StackOver.Hom.str_app sndOver W.left z
      _ = Y.str idPt := StackOver.Hom.str_app inv W.left idPt
      _ = W'.hom := hYstr
  let snd : W' ⟶ c.pair.quotient := Over.homMk f0 hcompat
  have hLsnd : L ≫ schemeStackMap f0 = sndOver.left := by
    rw [hf0']
    apply strongTrans_eq_of_pt
    intro T0 x
    let φ : ((L ≫ inv.left).app ⟨op T0⟩).toFunctor.obj x ⟶ x :=
      (Pseudofunctor.StrongTrans.isoApp η_left_inv ⟨op T0⟩).hom.toNatTrans.app x
    have hφ := hom_eq (yoneda.obj c.pair.quotient.left)
      ((sndOver.left.app ⟨op T0⟩).toFunctor.map φ)
    exact hφ
  refine ⟨{
    W := W'
    fst := fst
    snd := snd
    chart := chart
    chart_equiv := fun V => he V
    chart_fst := hLfst0
    chart_snd := hLsnd }, rfl⟩

end HodgeAtoms.Stack

