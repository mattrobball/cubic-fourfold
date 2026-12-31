module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_relation
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child1

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section construction

variable {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))





variable (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))


/-- Pulling back representatives respects the germ relation: if `(A, s)` and `(A', s')` agree
over a dense open `B ⊆ A ∩ A'`, their pullbacks agree over `F⁻¹(B)`. -/
theorem rationalSectionRepresentative.pullback_germ (r r' : rationalSectionRepresentative Y L)
    (h : rationalSectionGermRelation Y L r r') :
    rationalSectionGermRelation X (rationalSectionPullbackTarget φ hX hY L)
      (rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r)
      (rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r') := by
  obtain ⟨B, hBA, hagree⟩ := h
  let incl : ∀ {A A' : Set (dmFiniteTypeProperStacks.points Y)}, A ⊆ A' →
      (denseOpenSubterminal Y A ⟶ denseOpenSubterminal Y A') := fun hAA' =>
    { app := fun V => TypeCat.ofHom fun z => ⟨⟨fun T g t => hAA' (z.down.down T g t)⟩⟩
      naturality := fun _ _ _ => rfl }
  let hA : B.1 ⊆ r.denseOpen.val := fun x hx => (hBA hx).1
  let hA' : B.1 ⊆ r'.denseOpen.val := fun x hx => (hBA hx).2
  have keyPre : incl hA ≫ rationalSectionRepresentative.toSubterminalHom hY L r =
      incl hA' ≫ rationalSectionRepresentative.toSubterminalHom hY L r' := by
    ext V z
    exact hagree (op ⟨V.unop, z.down.down⟩)
  have key : (presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map (incl hA) ≫
        rationalSectionRepresentative.toSheafHom hY L r =
      (presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map (incl hA') ≫
        rationalSectionRepresentative.toSheafHom hY L r' := by
    unfold rationalSectionRepresentative.toSheafHom
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_left_symm,
      keyPre]
  refine ⟨⟨fPts ⁻¹' B.1,
      @Continuous.isOpen_preimage _ _ (dmFiniteTypeProperStacks.pointsTopology X)
        (dmFiniteTypeProperStacks.pointsTopology Y) fPts hfPts _ B.2.1,
      hPullDense _ B.2.1 B.2.2⟩, fun x hx => ⟨(hBA hx).1, (hBA hx).2⟩, ?_⟩
  intro W
  let f := (inducedEtaleRingedToposMorphism φ hY hX).geometric
  let U := rationalSectionPullbackUnit φ hX hY L
  let w := op W.unop.1
  let HB := Classical.choice (inverseImage_denseOpenSubterminal_unique φ hX hY fPts hfPtsEq
    B.1 B.2.1 W.unop.1 W.unop.2)
  let HA := Classical.choice (inverseImage_denseOpenSubterminal_unique φ hX hY fPts hfPtsEq
    r.denseOpen.val r.denseOpen.property.1 W.unop.1 (fun T g t => hA (W.unop.2 T g t)))
  let HA' := Classical.choice (inverseImage_denseOpenSubterminal_unique φ hX hY fPts hfPtsEq
    r'.denseOpen.val r'.denseOpen.property.1 W.unop.1 (fun T g t => hA' (W.unop.2 T g t)))
  have hk := congrArg (fun m => U.app w ((f.L.map m).hom.app w HB.default)) key
  simp only [Functor.map_comp] at hk
  refine Eq.trans ?_ (hk.trans ?_)
  · exact congrArg (fun z => U.app w ((f.L.map (rationalSectionRepresentative.toSheafHom hY L r)).hom.app w z))
      (@Subsingleton.elim _ (@Unique.instSubsingleton _ HA) _ _)
  · exact congrArg (fun z => U.app w ((f.L.map (rationalSectionRepresentative.toSheafHom hY L r')).hom.app w z))
      (@Subsingleton.elim _ (@Unique.instSubsingleton _ HA') _ _)


/-- On a chart in the domain, the representative gives a section of the underlying
sheaf. Any lift to the inverse image of the chart computes the pulled-back value. -/
theorem rationalSectionRepresentative.pullback_chart_eval
    (r : rationalSectionRepresentative Y L)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (hU : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (g : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ U.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme Y T
        ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp U.v) t ∈ r.denseOpen.val)
    (P : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hP : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (g : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ P.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp P.v) t ∈
          (rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r).denseOpen.val) :
    let J := etaleTopology Y.toSchPseudofunctor
    let H := (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj U)
    let f := (inducedEtaleRingedToposMorphism φ hY hX).geometric
    ∃ s : H ⟶ (sheafCompose J (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
        ((SheafOfModules.toSheaf _).obj
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L)),
      (∀ (T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (g : T ⟶ U),
        s.hom.app (op T) (((sheafificationAdjunction J (Type (u + 1))).unit.app
          (yoneda.obj U)).app (op T) g) =
        r.sectionData.val (op ⟨T, denseOpenEtale_mem_of_hom r.denseOpen.val g hU⟩)) ∧
      ∀ z : (f.L.obj H).obj.obj (op P),
        (rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r).sectionData.val
          (op ⟨P, hP⟩) =
        (rationalSectionPullbackUnit φ hX hY L).app (op P) ((f.L.map s).hom.app (op P) z) := by
  intro J H f
  obtain ⟨zU⟩ := (denseOpenSubterminal_obj_iff r.denseOpen.val U).mpr hU
  let a : yoneda.obj U ⟶ denseOpenSubterminal Y r.denseOpen.val := yonedaEquiv.symm zU
  let adj := sheafificationAdjunction J (Type (u + 1))
  let b := rationalSectionRepresentative.toSheafHom hY L r
  let k := (presheafToSheaf J (Type (u + 1))).map a
  refine ⟨k ≫ b, ?_, ?_⟩
  · have eq : adj.homEquiv (yoneda.obj U) _ (k ≫ b) =
        a ≫ rationalSectionRepresentative.toSubterminalHom hY L r := by
      rw [adj.homEquiv_naturality_left a b]
      exact congrArg (a ≫ ·) ((adj.homEquiv _ _).apply_symm_apply _)
    intro T g
    exact congrArg (fun t => t.app (op T) g) eq
  · intro z
    rw [Functor.map_comp]
    exact congrArg (fun x => (rationalSectionPullbackUnit φ hX hY L).app (op P)
      ((f.L.map b).hom.app (op P) x))
      (@Subsingleton.elim _ (inverseImage_denseOpenSubterminal_subsingleton
        φ hX hY r.denseOpen.val P) _ _)

end construction

end HodgeAtoms.Stack
