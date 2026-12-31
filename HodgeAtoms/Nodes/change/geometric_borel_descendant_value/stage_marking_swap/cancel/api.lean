module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.action_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.yoneda_restriction_cell
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.marked_map_pull_reindex
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

variable
    {B Y : Scheme.{0}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (hQ : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.symm.toEmbedding, η.of.property⟩⟩)

theorem markedMapReindexSlice_cancel_obj (i) (x : P.fullsubcategory.obj i) :
  ((markedMapReindexSlice sY m P σ hP).app i).toFunctor.obj
    (((markedMapReindexSlice sY m P σ.symm hQ).app i).toFunctor.obj x) = x := by
  obtain ⟨⟨⟨X, h⟩⟩, hx⟩ := x
  have he : (X.reindex σ.symm.toEmbedding).reindex σ.toEmbedding = X := by
    cases X with | mk C g hg =>
      cases C
      simp [PrestableMap.reindex, PointedPrestableFamily.reindex]
  change (⟨⟨⟨(X.reindex σ.symm.toEmbedding).reindex σ.toEmbedding, h⟩⟩, _⟩ : P.fullsubcategory.obj i) = _
  congr 3

theorem markedMapReindexSlice_cancel_app (i) :
  ((markedMapReindexSlice sY m P σ.symm hQ).vcomp
    (markedMapReindexSlice sY m P σ hP)).app i = (Pseudofunctor.StrongTrans.id P.fullsubcategory).app i := by
  let F := P.fullsubcategory
  let U := markedMapReindexSlice sY m P σ.symm hQ
  let V := markedMapReindexSlice sY m P σ hP
  have ho := markedMapReindexSlice_cancel_obj sY m P σ hP hQ
  apply Cat.Hom.ext
  change (U.app i).toFunctor ⋙ (V.app i).toFunctor = 𝟭 (F.obj i)
  refine CategoryTheory.Functor.ext (ho i) ?_
  intro x y f
  have eq : HEq ((V.app i).toFunctor.map ((U.app i).toFunctor.map f)) f := by
    apply markedMapFull_hom_ext m P _ _ (ho i x) (ho i y)
    exact (heq_of_eq (markedMapReindexSliceApp_map_curve_hom sY m P σ hP i
      ((U.app i).toFunctor.map f))).trans
        (heq_of_eq (markedMapReindexSliceApp_map_curve_hom sY m P σ.symm hQ i f))
  exact eq_of_heq (eq.trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)

theorem markedMapReindexSlice_nat_heq {i j : LocallyDiscrete (Over B)ᵒᵖ}
    (f : i ⟶ j) (x : P.fullsubcategory.obj i) :
    let V := markedMapReindexSlice sY m P σ hP
    let F := P.fullsubcategory
    let y := (V.app j).toFunctor.obj ((F.map f).toFunctor.obj x)
    y = (F.map f).toFunctor.obj ((V.app i).toFunctor.obj x) ∧
    HEq ((V.naturality f).hom.toNatTrans.app x) (𝟙 y) := by
  intro V F y
  have hy : y = (F.map f).toFunctor.obj ((V.app i).toFunctor.obj x) := by
    rfl
  exact ⟨hy, markedMapFull_hom_ext m P _ _ rfl hy.symm
    (heq_of_eq (markedMapReindexSliceNatObj_hom_curve_hom sY m P σ hP f x))⟩

theorem markedMapReindexSlice_cancel_nat {i j : LocallyDiscrete (Over B)ᵒᵖ}
    (f : i ⟶ j) (x : P.fullsubcategory.obj i) :
    HEq ((((markedMapReindexSlice sY m P σ.symm hQ).vcomp
      (markedMapReindexSlice sY m P σ hP)).naturality f).hom.toNatTrans.app x)
      (((𝟙 P.fullsubcategory : P.fullsubcategory ⟶ P.fullsubcategory).naturality f).hom.toNatTrans.app x) := by
  let F := P.fullsubcategory
  let U := markedMapReindexSlice sY m P σ.symm hQ
  let V := markedMapReindexSlice sY m P σ hP
  have ho := markedMapReindexSlice_cancel_obj sY m P σ hP hQ
  refine (heq_of_eq (vcomp_naturality_app_public U V f x)).trans ?_
  refine HEq.trans ?_ (heq_of_eq (Pseudofunctor.StrongTrans.id_naturality_hom_app (F := F) f x).symm)
  have combine : ∀ {C : Type 1} [Category.{0} C] (W : C ⥤ C)
      {a b c d : C} (u : a ⟶ b) (v : W.obj b ⟶ c),
      a = b → HEq u (𝟙 a) → W.obj b = c → HEq v (𝟙 (W.obj b)) →
      W.obj a = d → HEq (W.map u ≫ v) (𝟙 d) := by
    intro C inst W a b c d u v hab hu hc hv hd
    subst b c d
    rw [eq_of_heq hu, eq_of_heq hv, W.map_id, Category.id_comp]
  have hu := markedMapReindexSlice_nat_heq sY m P σ.symm hQ f x
  have hv := markedMapReindexSlice_nat_heq sY m P σ hP f ((U.app i).toFunctor.obj x)
  exact combine (V.app j).toFunctor _ _ hu.1 hu.2 hv.1 hv.2 (ho j _)

/-- Reindexing by inverse permutations cancels on the full slice pseudofunctor,
including its comparison cells. -/
theorem markedMapReindexSlice_cancel :
    (markedMapReindexSlice sY m P σ.symm hQ).vcomp (markedMapReindexSlice sY m P σ hP) =
      Pseudofunctor.StrongTrans.id P.fullsubcategory := by
  let F := P.fullsubcategory
  let U := markedMapReindexSlice sY m P σ.symm hQ
  let V := markedMapReindexSlice sY m P σ hP
  have ext : ∀ (α β : F ⟶ F), (∀ i, α.app i = β.app i) →
      (∀ {a b} (u : a ⟶ b) (x : F.obj a),
        HEq ((α.naturality u).hom.toNatTrans.app x) ((β.naturality u).hom.toNatTrans.app x)) →
      α = β := by
    rintro ⟨a,n,_,_,_⟩ ⟨b,n',_,_,_⟩ ha hn
    have : a = b := funext ha
    subst b
    congr 1
    funext i j f
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    exact eq_of_heq (hn f x)
  exact ext (U.vcomp V) (𝟙 F) (markedMapReindexSlice_cancel_app sY m P σ hP hQ)
    (fun f x => markedMapReindexSlice_cancel_nat sY m P σ hP hQ f x)

end HodgeAtoms.Stack
