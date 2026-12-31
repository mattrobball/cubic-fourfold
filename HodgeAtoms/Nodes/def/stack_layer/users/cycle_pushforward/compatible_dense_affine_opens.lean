module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.induced_coarse_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.selected_affine_open_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.dominant_equal_dimension_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.coarse_dense_affine_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Compatible dense affine opens of the coarse spaces of a proper dominant morphism

New-layer restatement (stacks over `Spec k` for a field `k`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old `compatibleDenseAffineOpens` (stated there over `Spec ℂ` at
universe 0). Nothing in it uses the complex numbers; the base field is kept because the
equal-dimension clause (finiteness of the function-field extension) is the dimension formula for
varieties, which fails over general bases (over a non-noetherian valuation ring of infinite rank,
`ℙ¹_S ⟶ S` is proper and dominant between integral schemes of the same, infinite, dimension).
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `k` be a field, `X`, `Y` stacks over `Spec k`, `W`, `V` integral closed substacks of `X`,
`Y`, and `q : W ⟶ V` a morphism over `k` that is proper and whose image on points is dense in
`|V|`. Then, for the selected coarse spaces `M_W`, `M_V` with their selected dense affine opens,
there are nonempty integral affine schemes `A`, `B`, a dominant morphism `g : A ⟶ B`, a morphism
`f : M_W ⟶ M_V` over `k` with dense image on points such that `π_W` followed by `f` is isomorphic to
`q` followed by `π_V`, and representable open immersions `jA : h_A ⟶ M_W`, `jB : h_B ⟶ M_V` of
dense image on points with `jB ∘ g = f ∘ jA`; if `W` and `V` have the same dimension, the extension
of function fields `κ(B) ⟶ κ(A)` along `g` is finite. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.compatible_dense_affine_opens"]
theorem compatibleDenseAffineOpens {k : Type u} [Field k]
    {X Y : StackOver (Spec (CommRingCat.of k))}
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hproper : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties X W)
      (closedSubstack_inherits_stack_properties Y V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology _)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints V.W.toStack))}) :
    let a := selectedCoarseDenseAffineOpen X W
    let b := selectedCoarseDenseAffineOpen Y V
    ∃ (A B : Scheme.{u}) (g : A ⟶ B) (_ : AlgebraicGeometry.IsIntegral A) (_ : AlgebraicGeometry.IsIntegral B) (_ : IsDominant g)
      (f : a.1 ⟶ b.1) (jA : yoneda.obj A ⟶ a.1.left.obj) (jB : yoneda.obj B ⟶ b.1.left.obj),
      DenseRange (Points.map f.left.hom) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (a.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
        (q.left.vcomp b.2.1.left)) ∧
      IsAffine A ∧ Nonempty A ∧ IsAffine B ∧ Nonempty B ∧
      (@IsOpenImmersion).presheaf jA ∧ DenseRange (Points.map jA) ∧
      (@IsOpenImmersion).presheaf jB ∧ DenseRange (Points.map jB) ∧
      yoneda.map g ≫ jB = jA ≫ f.left.hom ∧
      (W.dimension = V.dimension →
        letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
        FiniteDimensional B.functionField A.functionField) := by
  intro a b
  -- Step 1: Induced morphism of coarse moduli spaces f : a.1 ⟶ b.1 over Spec k
  have hf_exists : ∃ f : a.1 ⟶ b.1,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (a.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
        (q.left.vcomp b.2.1.left)) := by
    have huniq := inducedCoarseMorphism (W.W.toStackOver X) V.W.toStack.toSchPseudofunctor
      a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.1.left b.1.left
      a.2.1.left b.2.1.left a.2.2.2.2.2.2.2.1 q.left
    obtain ⟨f0, ⟨hmod0, _⟩⟩ := huniq
    have hw : f0 ≫ b.1.hom = a.1.hom := by
      have hBase := a.2.2.2.2.2.2.2.1.1 (AlgSpace.ofScheme.obj (Spec (CommRingCat.of k)))
        (W.W.toStackOver X).toBase
      have h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (a.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom a.1.hom.hom))
          (W.W.toStackOver X).toBase) := by
        have heq : a.2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom a.1.hom.hom) =
            (W.W.toStackOver X).toBase := Over.w a.2.1
        rw [heq]
        exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
      have h2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (a.2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (f0 ≫ b.1.hom).hom))
          (W.W.toStackOver X).toBase) := by
        have heq : a.2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (f0 ≫ b.1.hom).hom) =
            (W.W.toStackOver X).toBase := by
          apply strongTrans_eq_of_pt
          intro T x
          obtain ⟨m⟩ := hmod0
          have hm : f0.hom.app (op T)
              (pt a.1.left.obj ((a.2.1.left.app ⟨op T⟩).toFunctor.obj x)) =
              pt b.1.left.obj ((b.2.1.left.app ⟨op T⟩).toFunctor.obj
                ((q.left.app ⟨op T⟩).toFunctor.obj x)) :=
            hom_eq b.1.left.obj ((m.app ⟨op T⟩).toNatTrans.app x)
          have hstep : b.1.hom.hom.app (op T) (f0.hom.app (op T)
              (pt a.1.left.obj ((a.2.1.left.app ⟨op T⟩).toFunctor.obj x))) =
              b.1.hom.hom.app (op T) (pt b.1.left.obj
                ((b.2.1.left.app ⟨op T⟩).toFunctor.obj ((q.left.app ⟨op T⟩).toFunctor.obj x))) :=
            congrArg (b.1.hom.hom.app (op T)) hm
          have hstrV := b.2.1.str_app T ((q.left.app ⟨op T⟩).toFunctor.obj x)
          have hstrW := q.str_app T x
          exact hstep.trans (hstrV.trans hstrW)
        rw [heq]
        exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
      exact hBase.unique h2 h1
    exact ⟨Over.homMk f0 hw, hmod0⟩
  obtain ⟨f, hmod⟩ := hf_exists
  -- Helper: every point of `|h_T|` is `schemePoint T x` for some `x : T`
  have schemePoint_surj : ∀ (T : Scheme.{u}) (p : Points (yoneda.obj T)),
      ∃ x : T, schemePoint T x = p := by
    intro T p
    refine Points.ind (fun fp => ?_) p
    obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
    let _ := hK.toField
    let e : fp.S ≅ Spec (CommRingCat.of K) := e
    let s0 : fp.S := e.inv default
    let φ : fp.S ⟶ T := fp.x
    refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
  -- Helper: `Points.map (yoneda.map v) (schemePoint U z) = schemePoint Y (v z)`
  have schemePoint_map : ∀ {U Y : Scheme.{u}} (v : U ⟶ Y) (z : U),
      Points.map (yoneda.map v) (schemePoint U z) = schemePoint Y (v z) := by
    intro U Y v z
    simp only [schemePoint, Points.map_mk]
    refine Points.sound ⟨Spec (U.residueField z),
      ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (v.residueFieldMap z), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v z).symm
  -- Step 2: DenseRange (Points.map f.left.hom)
  have hfdense : DenseRange (Points.map f.left.hom) := by
    let πV_pts : dmFiniteTypeProperStacks.points V.W.toStack → Points b.1.left.obj :=
      fun x => Quot.liftOn (show StackPoints V.W.toStack from x)
        (fun fp => (Points.mk (⟨fp.S, fp.isSpecOfField,
          pt b.1.left.obj ((b.2.1.left.app ⟨op fp.S⟩).toFunctor.obj fp.x)⟩ :
          FieldPoint b.1.left.obj) : Points b.1.left.obj))
        (by
          rintro a0 b0 ⟨L, hL, i, k, ⟨e⟩⟩
          apply Points.sound
          refine ⟨L, hL, i, k, ?_⟩
          exact (hom_eq b.1.left.obj
              ((Cat.Hom.toNatIso (b.2.1.left.naturality i.op.toLoc)).hom.app a0.x)).symm.trans
            ((hom_eq b.1.left.obj ((b.2.1.left.app ⟨op L⟩).toFunctor.map e.hom)).trans
              (hom_eq b.1.left.obj
                ((Cat.Hom.toNatIso (b.2.1.left.naturality k.op.toLoc)).hom.app b0.x))))
    have hπV_cont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        inferInstance πV_pts := by
      change @Continuous _ _
        (⨆ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) V.W.toStack),
          TopologicalSpace.coinduced (StackPoints.ofScheme p) inferInstance)
        inferInstance πV_pts
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p =>
        continuous_coinduced_dom.2 ?_
      let u : yoneda.obj U ⟶ b.1.left.obj :=
        homOfStrongTrans (X := yoneda.obj U) (Y := b.1.left.obj) (p.vcomp b.2.1.left)
      have hfun : (πV_pts ∘ StackPoints.ofScheme p) =
          fun y : U => Points.map u (schemePoint U y) := by
        funext y
        simp only [Function.comp_apply, schemePoint, Points.map_mk]
        apply Points.sound
        refine ⟨Spec (U.residueField y),
          ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ?_⟩
        simp only [op_id]
        have hp_iso := (Cat.Hom.toNatIso (p.naturality (U.fromSpecResidueField y).op.toLoc)).hom.app
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
        have hmap_iso := (b.2.1.left.app ⟨op (Spec (U.residueField y))⟩).toFunctor.map hp_iso
        have heq := hom_eq b.1.left.obj hmap_iso
        simp [u, homOfStrongTrans] at heq ⊢
        exact heq.symm
      have hcont : Continuous (fun y : U => Points.map u (schemePoint U y)) :=
        continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u) continuous_coinduced_rng)
      have hcomp : Continuous (πV_pts ∘ StackPoints.ofScheme p) := hfun ▸ hcont
      exact hcomp
    have hπV_surj : Function.Surjective πV_pts := by
      intro y
      refine Points.ind (fun fp => ?_) y
      obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
      let _ : Field K := hK.toField
      let Kbar := AlgebraicClosure K
      let ι : Spec (CommRingCat.of Kbar) ⟶ fp.S :=
        Spec.map (CommRingCat.ofHom (algebraMap K Kbar)) ≫ e.inv
      let xbar : b.1.left.obj.obj (op (Spec (CommRingCat.of Kbar))) :=
        b.1.left.obj.map ι.op fp.x
      have hKbar_field : IsSpecOfField (Spec (CommRingCat.of Kbar)) :=
        ⟨CommRingCat.of Kbar, Field.toIsField Kbar, ⟨Iso.refl _⟩⟩
      have hy_eq : (Points.mk fp : Points b.1.left.obj) =
          Points.mk ⟨Spec (CommRingCat.of Kbar), hKbar_field, xbar⟩ := by
        refine Points.sound ⟨Spec (CommRingCat.of Kbar), hKbar_field, ι, 𝟙 _, ?_⟩
        simp [xbar]
      obtain ⟨x_obj, hp⟩ := b.2.2.2.2.2.2.2.1.2.exists_obj Kbar xbar
      refine ⟨(Quot.mk _ ⟨Spec (CommRingCat.of Kbar), hKbar_field, x_obj⟩ :
        StackPoints V.W.toStack), ?_⟩
      rw [hy_eq]
      exact congrArg (fun z => (Points.mk ⟨Spec (CommRingCat.of Kbar), hKbar_field, z⟩ :
        Points b.1.left.obj)) hp
    have himg_sub : πV_pts '' {y | ∃ a0 : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          (Quot.mk _ ⟨a0.S, a0.isSpecOfField, (q.left.app ⟨op a0.S⟩).toFunctor.obj a0.x⟩ :
            StackPoints V.W.toStack))} ⊆ Set.range (Points.map f.left.hom) := by
      rintro _ ⟨_, ⟨a0, rfl⟩, rfl⟩
      obtain ⟨m⟩ := hmod
      refine ⟨Points.mk ⟨a0.S, a0.isSpecOfField,
        pt a.1.left.obj ((a.2.1.left.app ⟨op a0.S⟩).toFunctor.obj a0.x)⟩, ?_⟩
      have hm : f.left.hom.app (op a0.S)
          (pt a.1.left.obj ((a.2.1.left.app ⟨op a0.S⟩).toFunctor.obj a0.x)) =
          pt b.1.left.obj ((b.2.1.left.app ⟨op a0.S⟩).toFunctor.obj
            ((q.left.app ⟨op a0.S⟩).toFunctor.obj a0.x)) :=
        hom_eq b.1.left.obj ((m.app ⟨op a0.S⟩).toNatTrans.app a0.x)
      rw [Points.map_mk]
      exact congrArg (fun z => (Points.mk ⟨a0.S, a0.isSpecOfField, z⟩ : Points b.1.left.obj)) hm
    have hdense_img : Dense (πV_pts '' {y | ∃ a0 : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          (Quot.mk _ ⟨a0.S, a0.isSpecOfField, (q.left.app ⟨op a0.S⟩).toFunctor.obj a0.x⟩ :
            StackPoints V.W.toStack))}) := by
      let _ := dmFiniteTypeProperStacks.pointsTopology V.W.toStack
      rw [dense_iff_inter_open]
      intro O hO ⟨y0, hy0⟩
      obtain ⟨z0, rfl⟩ := hπV_surj y0
      obtain ⟨z, hzS, hzO⟩ := hdense.exists_mem_open (hO.preimage hπV_cont) ⟨z0, hy0⟩
      exact ⟨πV_pts z, hzO, ⟨z, hzS, rfl⟩⟩
    exact hdense_img.mono himg_sub
  -- Step 3: Pullback of j_V along j_W ≫ f and pick a nonempty affine open A
  let VW : Scheme.{u} := a.2.2.1
  let jW : yoneda.obj VW ⟶ a.1.left.obj := a.2.2.2.1
  let hVW : IsAffine VW ∧ Nonempty VW ∧ AlgebraicGeometry.IsIntegral VW := a.2.2.2.2.2.2.2.2.1
  have hjW : (@IsOpenImmersion).presheaf jW := a.2.2.2.2.2.2.2.2.2.1
  have hdW : DenseRange (Points.map jW) := a.2.2.2.2.2.2.2.2.2.2
  let B : Scheme.{u} := b.2.2.1
  let jB : yoneda.obj B ⟶ b.1.left.obj := b.2.2.2.1
  let hB : IsAffine B ∧ Nonempty B ∧ AlgebraicGeometry.IsIntegral B := b.2.2.2.2.2.2.2.2.1
  have hjB : (@IsOpenImmersion).presheaf jB := b.2.2.2.2.2.2.2.2.2.1
  have hdB : DenseRange (Points.map jB) := b.2.2.2.2.2.2.2.2.2.2
  let _ : AlgebraicGeometry.IsIntegral VW := hVW.2.2
  let _ : AlgebraicGeometry.IsIntegral B := hB.2.2
  -- Helper: `points_mk_eq_iff` for `b.1.left.obj`
  have isSpecOfField_subsingleton : ∀ {S : Scheme.{u}}, IsSpecOfField S →
      Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  have points_mk_eq_iff : ∀ {M : SchemePresheaf.{u}} {x y : FieldPoint M},
      (Points.mk x : Points M) = Points.mk y ↔
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ x.S) (j : L ⟶ y.S),
          M.map i.op x.x = M.map j.op y.x := by
    intro M x y
    have hEq : _root_.Equivalence (fun u v : FieldPoint M =>
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ u.S) (j : L ⟶ v.S),
          M.map i.op u.x = M.map j.op v.x) :=
      { refl := fun u => ⟨u.S, u.isSpecOfField, 𝟙 u.S, 𝟙 u.S, rfl⟩
        symm := fun {u v} ⟨L, hL, i, j, e⟩ => ⟨L, hL, j, i, e.symm⟩
        trans := fun {u v w} ⟨L1, hL1, i1, j1, e1⟩ ⟨L2, hL2, i2, j2, e2⟩ => by
          let pt1 : L1 := Classical.choice (isSpecOfField_subsingleton hL1).2
          let pt2 : L2 := Classical.choice (isSpecOfField_subsingleton hL2).2
          have hpt : j1 pt1 = i2 pt2 :=
            @Subsingleton.elim _ (isSpecOfField_subsingleton v.isSpecOfField).1 _ _
          obtain ⟨z, -, -⟩ :=
            Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
          let P := Limits.pullback j1 i2
          let t : Spec (P.residueField z) ⟶ L1 :=
            P.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
          let s : Spec (P.residueField z) ⟶ L2 :=
            P.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
          have hcomp : t ≫ j1 = s ≫ i2 := by
            simp [t, s, Category.assoc, Limits.pullback.condition]
          refine ⟨Spec (P.residueField z), ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            t ≫ i1, s ≫ j2, ?_⟩
          calc M.map (t ≫ i1).op u.x
              = M.map t.op (M.map i1.op u.x) := by simp [op_comp, Functor.map_comp]
            _ = M.map t.op (M.map j1.op v.x) := by rw [e1]
            _ = M.map (t ≫ j1).op v.x := by simp [op_comp, Functor.map_comp]
            _ = M.map (s ≫ i2).op v.x := by rw [hcomp]
            _ = M.map s.op (M.map i2.op v.x) := by simp [op_comp, Functor.map_comp]
            _ = M.map s.op (M.map j2.op w.x) := by rw [e2]
            _ = M.map (s ≫ j2).op w.x := by simp [op_comp, Functor.map_comp] }
    exact ⟨fun h => hEq.eqvGen_iff.mp (Points.eqvGen_of_mk_eq h), fun h => Points.sound h⟩
  have chartPreimage_eq_sndRange : ∀ {M : SchemePresheaf.{u}} {V0 U0 : Scheme.{u}}
      (φ : yoneda.obj V0 ⟶ M) (hφ : (@IsOpenImmersion).presheaf φ) (u : yoneda.obj U0 ⟶ M),
      (fun y : U0 => Points.map u (schemePoint U0 y)) ⁻¹' Set.range (Points.map φ) =
        Set.range (hφ.rep.snd u) := by
    intro M V0 U0 φ hφ u
    ext y
    constructor
    · rintro ⟨q0, hq0⟩
      revert hq0
      refine Points.ind (fun a0 hq0 => ?_) q0
      let xy : Spec (U0.residueField y) ⟶ U0 := U0.fromSpecResidueField y
      obtain ⟨L, hL, i, l0, he⟩ := (points_mk_eq_iff
        (x := ⟨a0.S, a0.isSpecOfField, φ.app _ a0.x⟩)
        (y := ⟨Spec (U0.residueField y), ⟨U0.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          u.app _ xy⟩)).1 (by simpa only [schemePoint, Points.map_mk, xy] using hq0)
      have hEq : φ.app (op L) (i ≫ a0.x) = u.app (op L) (l0 ≫ xy) := by
        calc φ.app (op L) (i ≫ a0.x)
            = φ.app (op L) ((yoneda.obj V0).map i.op a0.x) := by simp
          _ = M.map i.op (φ.app (op a0.S) a0.x) := by simpa using (φ.naturality_apply i.op a0.x)
          _ = M.map l0.op (u.app _ xy) := he
          _ = u.app (op L) ((yoneda.obj U0).map l0.op xy) := by
              simpa using (u.naturality_apply l0.op xy).symm
          _ = u.app (op L) (l0 ≫ xy) := by simp
      have hnat : yoneda.map (i ≫ a0.x) ≫ φ = yoneda.map (l0 ≫ xy) ≫ u := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
        exact hEq
      let ℓ : L ⟶ hφ.rep.pullback u := hφ.rep.lift' (i ≫ a0.x) (l0 ≫ xy) hnat
      let ptL : L := Classical.choice (isSpecOfField_subsingleton hL).2
      refine ⟨ℓ ptL, ?_⟩
      rw [← Scheme.Hom.comp_apply ℓ (hφ.rep.snd u), hφ.rep.lift'_snd (i ≫ a0.x) (l0 ≫ xy) hnat,
        Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply y (l0 ptL)
    · rintro ⟨z, rfl⟩
      refine ⟨Points.map (yoneda.map (hφ.rep.fst' u)) (schemePoint (hφ.rep.pullback u) z), ?_⟩
      have hw : yoneda.map (hφ.rep.fst' u) ≫ φ = yoneda.map (hφ.rep.snd u) ≫ u := by
        simpa [hφ.rep.map_fst' u] using hφ.rep.w u
      rw [← pointsMap_comp, hw, pointsMap_comp, schemePoint_map]
  have jB_range_open : IsOpen (Set.range (Points.map jB)) := by
    rw [isOpen_iSup_iff]
    intro U0
    rw [isOpen_iSup_iff]
    intro u
    rw [isOpen_coinduced, chartPreimage_eq_sndRange jB hjB u]
    have _ : IsOpenImmersion (hjB.rep.snd u) := hjB.property_snd u
    exact (hjB.rep.snd u).isOpenEmbedding.isOpen_range
  let U : Scheme.{u} := hjB.rep.pullback (jW ≫ f.left.hom)
  let pW : U ⟶ VW := hjB.rep.snd (jW ≫ f.left.hom)
  let pB : U ⟶ B := hjB.rep.fst' (jW ≫ f.left.hom)
  have _ : IsOpenImmersion pW := hjB.property_snd (jW ≫ f.left.hom)
  have hUne : Nonempty U := by
    have hjB_ne : (Set.range (Points.map jB)).Nonempty := by
      obtain ⟨b0⟩ := hB.2.1
      exact ⟨Points.map jB (schemePoint B b0), ⟨schemePoint B b0, rfl⟩⟩
    have hpre_open : IsOpen ((Points.map f.left.hom) ⁻¹' Set.range (Points.map jB)) :=
      jB_range_open.preimage (pointsMap_continuous f.left.hom)
    have hpre_ne : ((Points.map f.left.hom) ⁻¹' Set.range (Points.map jB)).Nonempty := by
      obtain ⟨x, hx⟩ := hfdense.exists_mem_open jB_range_open hjB_ne
      exact ⟨x, hx⟩
    obtain ⟨pw, hz_pre⟩ := hdW.exists_mem_open hpre_open hpre_ne
    obtain ⟨w, rfl⟩ := schemePoint_surj VW pw
    have hmem : w ∈ Set.range pW := by
      rw [← chartPreimage_eq_sndRange jB hjB (jW ≫ f.left.hom)]
      change Points.map (jW ≫ f.left.hom) (schemePoint VW w) ∈ Set.range (Points.map jB)
      rw [pointsMap_comp]
      exact hz_pre
    obtain ⟨u0, _⟩ := hmem
    exact ⟨u0⟩
  have hA_exists : ∃ (A : Scheme.{u}) (i : A ⟶ U),
      IsAffine A ∧ Nonempty A ∧ IsOpenImmersion i := by
    obtain ⟨u0⟩ := hUne
    obtain ⟨_, ⟨W0, hW0, rfl⟩, hu0, -⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ u0) isOpen_univ
    exact ⟨(W0 : Scheme.{u}), Scheme.Opens.ι W0, hW0, ⟨⟨u0, hu0⟩⟩, inferInstance⟩
  obtain ⟨A, i, hA_aff, hA_ne, hi_open⟩ := hA_exists
  let _ : IsOpenImmersion i := hi_open
  let _ : Nonempty A := hA_ne
  let g : A ⟶ B := i ≫ pB
  let jA : yoneda.obj A ⟶ a.1.left.obj := yoneda.map (i ≫ pW) ≫ jW
  have hA_int : AlgebraicGeometry.IsIntegral A := isIntegral_of_isOpenImmersion (i ≫ pW)
  have hjA : (@IsOpenImmersion).presheaf jA := by
    have hiW : (@IsOpenImmersion).presheaf (yoneda.map (i ≫ pW)) :=
      MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion (i ≫ pW))
    exact MorphismProperty.comp_mem _ _ _ hiW hjW
  have hdA : DenseRange (Points.map jA) := by
    have hdense_iW : DenseRange (i ≫ pW) :=
      (i ≫ pW).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty (i ≫ pW))
    rw [DenseRange, dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨pw, hzO⟩ := hdW.exists_mem_open hO hOne
    obtain ⟨w, rfl⟩ := schemePoint_surj VW pw
    have hcont_chart : Continuous (fun y : VW => Points.map jW (schemePoint VW y)) :=
      continuous_iSup_rng (i := VW) (continuous_iSup_rng (i := jW) continuous_coinduced_rng)
    obtain ⟨x, hxO⟩ :=
      hdense_iW.exists_mem_open (hO.preimage hcont_chart) ⟨w, hzO⟩
    refine ⟨Points.map jA (schemePoint A x), ?_, ⟨schemePoint A x, rfl⟩⟩
    change Points.map (yoneda.map (i ≫ pW) ≫ jW) (schemePoint A x) ∈ O
    rw [pointsMap_comp, schemePoint_map]
    exact hxO
  have hcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom := by
    dsimp only [g, jA, pB, pW]
    rw [Functor.map_comp, Category.assoc, hjB.rep.map_fst', hjB.rep.w,
      ← Category.assoc, ← Functor.map_comp, Category.assoc]
  have hg_dom : IsDominant g := by
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_inter_open]
    intro W0 hW0 hW0ne
    -- Image of `W0` in `|b.1.left.obj|` under `jB` is open and nonempty
    have hchart_open : IsOpen ((fun y : B => Points.map jB (schemePoint B y)) '' W0) := by
      rw [isOpen_iSup_iff]
      intro U0
      rw [isOpen_iSup_iff]
      intro u
      rw [isOpen_coinduced]
      have hset : (fun z : U0 => Points.map u (schemePoint U0 z)) ⁻¹'
          ((fun y : B => Points.map jB (schemePoint B y)) '' W0) =
          hjB.rep.snd u '' (hjB.rep.fst' u ⁻¹' W0) := by
        ext z
        constructor
        · rintro ⟨y, hyW0, hyz⟩
          let xy : Spec (B.residueField y) ⟶ B := B.fromSpecResidueField y
          let xz : Spec (U0.residueField z) ⟶ U0 := U0.fromSpecResidueField z
          obtain ⟨L, hL, i1, i2, he⟩ := (points_mk_eq_iff
            (x := ⟨Spec (B.residueField y), ⟨B.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              jB.app _ xy⟩)
            (y := ⟨Spec (U0.residueField z), ⟨U0.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              u.app _ xz⟩)).1 (by simpa only [schemePoint, Points.map_mk, xy, xz] using hyz)
          have hEq : jB.app (op L) (i1 ≫ xy) = u.app (op L) (i2 ≫ xz) := by
            calc jB.app (op L) (i1 ≫ xy)
                = jB.app (op L) ((yoneda.obj B).map i1.op xy) := by simp
              _ = b.1.left.obj.map i1.op (jB.app _ xy) := by
                  simpa using (jB.naturality_apply i1.op xy)
              _ = b.1.left.obj.map i2.op (u.app _ xz) := he
              _ = u.app (op L) ((yoneda.obj U0).map i2.op xz) := by
                  simpa using (u.naturality_apply i2.op xz).symm
              _ = u.app (op L) (i2 ≫ xz) := by simp
          have hnat : yoneda.map (i1 ≫ xy) ≫ jB = yoneda.map (i2 ≫ xz) ≫ u := by
            apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
            exact hEq
          let ℓ : L ⟶ hjB.rep.pullback u := hjB.rep.lift' (i1 ≫ xy) (i2 ≫ xz) hnat
          let ptL : L := Classical.choice (isSpecOfField_subsingleton hL).2
          refine ⟨ℓ ptL, ?_, ?_⟩
          · rw [Set.mem_preimage, ← Scheme.Hom.comp_apply ℓ (hjB.rep.fst' u),
              hjB.rep.lift'_fst (i1 ≫ xy) (i2 ≫ xz) hnat, Scheme.Hom.comp_apply,
              Scheme.fromSpecResidueField_apply y (i1 ptL)]
            exact hyW0
          · rw [← Scheme.Hom.comp_apply ℓ (hjB.rep.snd u),
              hjB.rep.lift'_snd (i1 ≫ xy) (i2 ≫ xz) hnat, Scheme.Hom.comp_apply]
            exact Scheme.fromSpecResidueField_apply z (i2 ptL)
        · rintro ⟨p0, hp0, rfl⟩
          refine ⟨hjB.rep.fst' u p0, hp0, ?_⟩
          have hw : yoneda.map (hjB.rep.fst' u) ≫ jB = yoneda.map (hjB.rep.snd u) ≫ u := by
            simpa [hjB.rep.map_fst' u] using hjB.rep.w u
          calc Points.map jB (schemePoint B (hjB.rep.fst' u p0))
              = Points.map (yoneda.map (hjB.rep.fst' u) ≫ jB)
                  (schemePoint (hjB.rep.pullback u) p0) := by
                rw [pointsMap_comp, schemePoint_map]
            _ = Points.map (yoneda.map (hjB.rep.snd u) ≫ u)
                  (schemePoint (hjB.rep.pullback u) p0) := by rw [hw]
            _ = Points.map u (schemePoint U0 (hjB.rep.snd u p0)) := by
                rw [pointsMap_comp, schemePoint_map]
      rw [hset]
      have hpre : IsOpen (hjB.rep.fst' u ⁻¹' W0) := hW0.preimage (hjB.rep.fst' u).continuous
      have _ : IsOpenImmersion (hjB.rep.snd u) := hjB.property_snd u
      exact (hjB.rep.snd u).isOpenEmbedding.isOpenMap _ hpre
    have hchart_ne : ((fun y : B => Points.map jB (schemePoint B y)) '' W0).Nonempty :=
      hW0ne.image _
    have hcomp_dense : DenseRange (Points.map (jA ≫ f.left.hom)) := by
      have hfun : Points.map (jA ≫ f.left.hom) = Points.map f.left.hom ∘ Points.map jA :=
        funext fun x => pointsMap_comp jA f.left.hom x
      rw [hfun]
      exact hfdense.comp hdA (pointsMap_continuous f.left.hom)
    obtain ⟨pa, y, hyW0, hpa⟩ :=
      hcomp_dense.exists_mem_open hchart_open hchart_ne
    obtain ⟨x, rfl⟩ := schemePoint_surj A pa
    have hpt_eq : Points.map jB (schemePoint B (g x)) = Points.map jB (schemePoint B y) := by
      calc Points.map jB (schemePoint B (g x))
          = Points.map (yoneda.map g ≫ jB) (schemePoint A x) := by
            rw [pointsMap_comp, schemePoint_map]
        _ = Points.map (jA ≫ f.left.hom) (schemePoint A x) := by rw [hcomm]
        _ = Points.map jB (schemePoint B y) := hpa.symm
    have _ : Mono jB := by
      apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hjB
      intro C D φ _
      exact (inferInstance : Mono φ)
    let xy1 : Spec (B.residueField (g x)) ⟶ B := B.fromSpecResidueField (g x)
    let xy2 : Spec (B.residueField y) ⟶ B := B.fromSpecResidueField y
    obtain ⟨L, hL, i1, i2, he⟩ := (points_mk_eq_iff
      (x := ⟨Spec (B.residueField (g x)),
        ⟨B.residueField (g x), Field.toIsField _, ⟨Iso.refl _⟩⟩, jB.app _ xy1⟩)
      (y := ⟨Spec (B.residueField y),
        ⟨B.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, jB.app _ xy2⟩)).1 (by
        simpa only [schemePoint, Points.map_mk, xy1, xy2] using hpt_eq)
    have hEq : jB.app (op L) (i1 ≫ xy1) = jB.app (op L) (i2 ≫ xy2) := by
      calc jB.app (op L) (i1 ≫ xy1)
          = jB.app (op L) ((yoneda.obj B).map i1.op xy1) := by simp
        _ = b.1.left.obj.map i1.op (jB.app _ xy1) := by simpa using (jB.naturality_apply i1.op xy1)
        _ = b.1.left.obj.map i2.op (jB.app _ xy2) := he
        _ = jB.app (op L) ((yoneda.obj B).map i2.op xy2) := by
            simpa using (jB.naturality_apply i2.op xy2).symm
        _ = jB.app (op L) (i2 ≫ xy2) := by simp
    have hnat : yoneda.map (i1 ≫ xy1) ≫ jB = yoneda.map (i2 ≫ xy2) ≫ jB := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact hEq
    have hmor : i1 ≫ xy1 = i2 ≫ xy2 := yoneda.map_injective ((cancel_mono jB).mp hnat)
    let ptL : L := Classical.choice (isSpecOfField_subsingleton hL).2
    have hgx : g x = y := by
      have h1 := Scheme.fromSpecResidueField_apply (g x) (i1 ptL)
      have h2 := Scheme.fromSpecResidueField_apply y (i2 ptL)
      rw [← h1, ← h2]
      exact congrArg (fun φ : L ⟶ B => φ ptL) hmor
    exact ⟨y, hyW0, ⟨x, hgx⟩⟩
  -- Step 4: Equal dimension implies finite function-field extension
  have hfin : W.dimension = V.dimension →
      letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
      FiniteDimensional B.functionField A.functionField := by
    intro hd
    haveI : AlgebraicGeometry.IsIntegral A := hA_int
    haveI : AlgebraicGeometry.IsIntegral VW := hVW.2.2
    haveI : AlgebraicGeometry.IsIntegral B := hB.2.2
    haveI : IsAffine A := hA_aff
    haveI : IsAffine B := hB.1
    haveI : IsDominant g := hg_dom
    haveI : Nonempty A := hA_ne
    haveI : Nonempty VW := hVW.2.1
    haveI : Nonempty B := hB.2.1
    haveI : IsOpenImmersion (i ≫ pW) := by
      apply MorphismProperty.comp_mem
      · exact hi_open
      · exact hjB.property_snd _
    have h_dim_VW : topologicalKrullDim VW = W.dimension :=
      coarseDenseAffineDimension X W
    have h_dim_B : topologicalKrullDim B = V.dimension :=
      coarseDenseAffineDimension Y V
    have h_dim_A_VW : topologicalKrullDim A = topologicalKrullDim VW := by
      obtain ⟨sVW, hLFT⟩ := selectedAffineOpenFiniteType X W
      haveI : LocallyOfFiniteType sVW := hLFT
      exact topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType sVW
        (i ≫ pW).isOpenEmbedding
    have h_dim_eq : topologicalKrullDim A = topologicalKrullDim B := by
      calc topologicalKrullDim A = topologicalKrullDim VW := h_dim_A_VW
        _ = W.dimension := h_dim_VW
        _ = V.dimension := hd
        _ = topologicalKrullDim B := h_dim_B.symm
    let sB : B ⟶ Spec (CommRingCat.of k) := yoneda.preimage (jB ≫ b.1.hom.hom)
    let sVW : VW ⟶ Spec (CommRingCat.of k) := yoneda.preimage (jW ≫ a.1.hom.hom)
    let sA : A ⟶ Spec (CommRingCat.of k) := (i ≫ pW) ≫ sVW
    have : LocallyOfFiniteType sB := coarseDenseAffine_locallyOfFiniteType Y V
    have : LocallyOfFiniteType sVW := coarseDenseAffine_locallyOfFiniteType X W
    have : LocallyOfFiniteType sA := inferInstance
    have hg_over : g ≫ sB = sA := by
      apply yoneda.map_injective
      simp only [Functor.map_comp, sB, sA, sVW, Functor.map_preimage]
      calc yoneda.map g ≫ jB ≫ b.1.hom.hom
          = (yoneda.map g ≫ jB) ≫ b.1.hom.hom := (Category.assoc _ _ _).symm
        _ = (jA ≫ f.left.hom) ≫ b.1.hom.hom := by rw [hcomm]
        _ = jA ≫ (f.left.hom ≫ b.1.hom.hom) := Category.assoc _ _ _
        _ = jA ≫ a.1.hom.hom := by
            have hfw : f.left.hom ≫ b.1.hom.hom = a.1.hom.hom :=
              congrArg (fun φ : a.1.left ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of k)) => φ.hom)
                (Over.w f)
            rw [hfw]
        _ = yoneda.map (i ≫ pW) ≫ jW ≫ a.1.hom.hom := by
            dsimp only [jA]
            exact Category.assoc _ _ _
    exact dominantEqualDimensionFinite A B sA sB g hg_over h_dim_eq
  exact ⟨A, B, g, hA_int, hB.2.2, hg_dom, f, jA, jB, hfdense, hmod,
    hA_aff, hA_ne, hB.1, hB.2.1, hjA, hdA, hjB, hdB, hcomm, hfin⟩

end HodgeAtoms.Stack
