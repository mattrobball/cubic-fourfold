module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.represented_labels
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.geometric_power
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.atlas_dim_bounds
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.test_scheme_torsor
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.split_torus_connected_fibres
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.IdentitySubgroup

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HomotopyFixedFiber
open HodgeAtoms.Stack
universe u v w z

/-- If the vertical automorphisms of a labelled family over an algebraically closed field are
the points of a scheme finite unramified over a rank-one torus, then either that scheme is
finite, or some positive power of every label lifts to an automorphism, multiplicatively. -/
theorem finite_or_exists_labelled_power {C : Type v} [Category.{w} C]
    [CartesianMonoidalCategory C] {T : Grp C} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {K : Type u} [Field K] [IsAlgClosed K] (J : Over (Spec (.of K)) ⥤ C)
    (e : ∀ W : Over (Spec (.of K)),
      (W ⟶ (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin 1))).X) ≃* (J.obj W ⟶ T.X))
    (he : ∀ {W V : Over (Spec (.of K))} (f : V ⟶ W) x, e V (f ≫ x) = J.map f ≫ e W x)
    (Z : (Over (Spec (.of K)))ᵒᵖ ⥤ A.action.Grothendieck)
    (hZ : ∀ W, (Z.obj (op W)).base =
      (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op (J.obj W)))
    {E : Over (Spec (.of K))} (p : E ⟶ (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin 1))).X)
    [IsFinite p.left] [FormallyUnramified p.left]
    (a : ∀ W : Over (Spec (.of K)), (W ⟶ E) → Aut (Z.obj (op W)))
    (ha : ∀ W, Function.Injective (a W))
    (hv : ∀ W t, (∃ x, a W x = t) ↔ (t.asIso.hom).base.base = 𝟙 _)
    (hn : ∀ {W V : Over (Spec (.of K))} (f : V ⟶ W) (x : W ⟶ E),
      (a W x).asIso.hom ≫ Z.map f.op = Z.map f.op ≫ (a V (f ≫ x)).asIso.hom)
    (hl : ∀ W x, (a W x).asIso.hom.base =
      eqToHom (hZ W) ≫
      singleObjSectionLabel (P := yonedaGrp.obj T) (op (J.obj W)) (e W (x ≫ p)) ≫
      eqToHom (hZ W).symm) :
    Finite E.left ∨ ∃ (n : ℕ) (_ : 0 < n)
      (σ : ∀ W : Over (Spec (.of K)),
        (yonedaGrp.obj T).obj (op (J.obj W)) →* Aut (Z.obj (op W))),
      (∀ {W V : Over (Spec (.of K))} (f : V ⟶ W)
        (g : (yonedaGrp.obj T).obj (op (J.obj W))),
        (σ W g).asIso.hom ≫ Z.map f.op =
          Z.map f.op ≫ (σ V ((yonedaGrp.obj T).map (J.map f).op g)).asIso.hom) ∧
      ∀ (W : Over (Spec (.of K))) (g : (yonedaGrp.obj T).obj (op (J.obj W))),
        (σ W g).asIso.hom.base = eqToHom (hZ W) ≫
          singleObjSectionLabel (P := yonedaGrp.obj T) (op (J.obj W)) (g ^ n) ≫
          eqToHom (hZ W).symm := by
  obtain ⟨g, hp, h1, hm⟩ := exists_group_of_geometric_labels A hF J e Z hZ p a ha hv hn hl
  let H := TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin 1))
  let q : Grp.mk E ⟶ H := Grp.ofHom p
  by_cases hfin : Finite E.left
  · exact Or.inl hfin
  right
  have hinf : Infinite (Grp.mk E).X.left := not_finite_iff_infinite.mp hfin
  have hpb := TauCeti.GroupScheme.isPullback_kernel_left q
  have hkf : IsFinite (kernel q).X.hom :=
    MorphismProperty.of_isPullback hpb (inferInstance : IsFinite p.left)
  have hu : FormallyUnramified (kernel q).X.hom :=
    MorphismProperty.of_isPullback hpb (inferInstance : FormallyUnramified p.left)
  have het : Etale (kernel q).X.hom := Etale.of_formallyUnramified_of_flat _
  have hT : IsSplitTorusOver H :=
    ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso K (ULift (Fin 1))).symm⟩⟩
  have hcomm := hT.isCommMonObj
  have hsm := splitTorus_groupScheme_smooth (R := K) 1
  have hred := Scheme.Hom.isReduced_of_smooth H.X.hom
  have hg := isSplitTorusOver_geometricallyConnected hT
  have hc := GeometricallyConnected.connectedSpace_of_subsingleton H.X.hom
  have hir := Stacks.AlgebraicGeometry.irreducibleSpace_of_connectedSpace H.X
  have hcompact : CompactSpace H.X.left := by
    unfold H
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_X_left]
    infer_instance
  have hdim : topologicalKrullDim H.X.left ≤ 1 := by
    unfold H
    rw [splitTorus_topologicalKrullDim]
    simp
  have hcE : CompactSpace (Grp.mk E).X.left := QuasiCompact.compactSpace_of_compactSpace p.left
  have hft : LocallyOfFiniteType (Grp.mk E).X.hom := by
    change LocallyOfFiniteType E.hom
    rw [← Over.w p]
    infer_instance
  obtain ⟨n, hn0, ψ, hψ⟩ := exists_power_lift_of_infinite q hdim
  let t (W : Over (Spec (.of K))) (g : J.obj W ⟶ T.X) : W ⟶ E := (e W).symm g ≫ ψ.hom.hom
  have ht {W V : Over (Spec (.of K))} (f : V ⟶ W) (g : J.obj W ⟶ T.X) :
      f ≫ t W g = t V (J.map f ≫ g) := by
    unfold t
    rw [← Category.assoc]
    refine congrArg (· ≫ ψ.hom.hom) ?_
    apply (e V).injective
    rw [he, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  let σ (W : Over (Spec (.of K))) :
      (yonedaGrp.obj T).obj (op (J.obj W)) →* Aut (Z.obj (op W)) :=
    { toFun := fun g => a W (t W g)
      map_one' := by
        refine (congrArg (a W) ?_).trans (h1 W)
        exact (congrArg (· ≫ ψ.hom.hom) (map_one (e W).symm)).trans (MonObj.one_comp ψ.hom.hom)
      map_mul' := fun x y => by
        refine (congrArg (a W) ?_).trans (hm W _ _)
        exact (congrArg (· ≫ ψ.hom.hom) (map_mul (e W).symm _ _)).trans
          (MonObj.mul_comp _ _ ψ.hom.hom) }
  refine ⟨n, hn0, σ, ?_, ?_⟩
  · intro W V f g
    refine (hn f (t W g)).trans ?_
    exact congrArg (fun x => Z.map f.op ≫ (a V x).asIso.hom) (ht f g)
  · intro W g
    refine (hl W (t W g)).trans ?_
    refine congrArg (fun x => eqToHom (hZ W) ≫
      singleObjSectionLabel (P := yonedaGrp.obj T) (op (J.obj W)) x ≫ eqToHom (hZ W).symm) ?_
    have h₁ : t W g ≫ p = (e W).symm g ^ n := by
      refine (Category.assoc _ _ _).trans ((congrArg ((e W).symm g ≫ ·) hψ).trans ?_)
      rw [MonObj.comp_pow, Category.comp_id]
    rw [h₁]
    exact (map_pow (e W) _ n).trans (congrArg (· ^ n) ((e W).apply_symm_apply g))
end HodgeAtoms.HomotopyFixedFiber
