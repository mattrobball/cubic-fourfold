module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Identification of the pairwise overlap with the base change of `w i` along
`f i j`: the representing property `hrep`, together with representability of
`o j` by open immersions (which controls morphisms, not only objects), gives a
fibrewise equivalence from `O i ×_D O j` to `O i ×_{U i} V i j` carrying the
second projection to `wV i j` up to modification. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_initial_initiality_basechange_equiv"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairInitialInitialityBasechangeEquiv
    (D Oi Oj : StackInGroupoids.{u})
    (oi : StackInGroupoids.Hom Oi D) (oj : StackInGroupoids.Hom Oj D)
    (Ui Uj V : Scheme.{u})
    (wi : StackInGroupoids.Hom Oi (schemeStack Ui))
    (wj : StackInGroupoids.Hom Oj (schemeStack Uj))
    (f : V ⟶ Ui) (g : V ⟶ Uj)
    (hrep : ∀ (T : Scheme.{u}) (zi : (Oi).toSchPseudofunctor.obj ⟨op T⟩)
        (uj : T ⟶ Uj),
        (∃ (zj : (Oj).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((oi).app ⟨op T⟩).toFunctor.obj zi ≅
            ((oj).app ⟨op T⟩).toFunctor.obj zj),
          pt (yoneda.obj Uj) (((wj).app ⟨op T⟩).toFunctor.obj zj) = uj) ↔
        ∃ v : T ⟶ V,
          v ≫ f = pt (yoneda.obj Ui) (((wi).app ⟨op T⟩).toFunctor.obj zi) ∧
          v ≫ g = uj)
    (hopenj : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D),
      ∃ (R : SpaceRep oj t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (hf : IsOpenImmersion f)
    (wV : StackInGroupoids.Hom (twoFibreProductStack oi oj) (schemeStack V))
    (hfcompat : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((wV).vcomp (ofPresheafHom (yoneda.map f)))
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} oi oj).vcomp wi))) :
    ∃ e : StackInGroupoids.Hom (twoFibreProductStack oi oj)
        (twoFibreProductStack wi (show StackInGroupoids.Hom (schemeStack V) (schemeStack Ui) from ofPresheafHom (yoneda.map f))),
      (∀ b : Scheme.{u}ᵒᵖ, ((e.app ⟨b⟩).toFunctor).IsEquivalence) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} wi
          (show StackInGroupoids.Hom (schemeStack V) (schemeStack Ui) from ofPresheafHom (yoneda.map f)))) wV) := by
  classical
  obtain ⟨μ⟩ := hfcompat
  obtain ⟨μsymm⟩ := HodgeAtoms.Stack.nonempty_modification_symm
    (G := (schemeStack Ui).toSchPseudofunctor) (fun _ => inferInstance) ⟨μ⟩
  let β : StackInGroupoids.Hom (schemeStack V) (schemeStack Ui) :=
    show StackInGroupoids.Hom (schemeStack V) (schemeStack Ui)
      from ofPresheafHom (yoneda.map f)
  have hhom : ∀ {S : Scheme.{u}} {T : LocallyDiscrete Scheme.{u}ᵒᵖ}
      {a b : ((schemeStack S).toSchPseudofunctor.obj T)} (u v : a ⟶ b), u = v := by
    intro S T a b u v
    obtain ⟨u⟩ := u
    obtain ⟨v⟩ := v
    congr
  let cell : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} oi oj).vcomp wi)
      (wV.vcomp β) :=
    { hom := ⟨μsymm⟩
      inv := ⟨μ⟩
      hom_inv_id := by
        ext T x
        exact hhom _ _
      inv_hom_id := by
        ext T x
        exact hhom _ _ }
  let e : StackInGroupoids.Hom (twoFibreProductStack oi oj)
      (twoFibreProductStack wi β) :=
    TauCeti.Stack.twoFiberProduct.lift wi β
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} oi oj) wV cell
  refine ⟨e, ?_, ?_⟩
  · intro b
    haveI hess : ((e.app ⟨b⟩).toFunctor).EssSurj := by
      constructor
      intro y
      have hptwi : pt (yoneda.obj Ui) (((wi).app ⟨b⟩).toFunctor.obj y.fst) =
          pt (yoneda.obj V) y.snd ≫ f :=
        Discrete.eq_of_hom y.iso.hom
      obtain ⟨zj, ε, -⟩ := (hrep b.unop y.fst (pt (yoneda.obj V) y.snd ≫ g)).mpr
        ⟨pt (yoneda.obj V) y.snd, hptwi.symm, rfl⟩
      let x : CategoricalPullback (((oi).app ⟨b⟩).toFunctor) (((oj).app ⟨b⟩).toFunctor) :=
        ⟨y.fst, zj, ε⟩
      have hvx : pt (yoneda.obj V) (((wV).app ⟨b⟩).toFunctor.obj x) =
          pt (yoneda.obj V) y.snd := by
        haveI := hf
        apply (CategoryTheory.cancel_mono f).mp
        have hμ := hom_eq (yoneda.obj Ui) ((μ.app ⟨b⟩).toNatTrans.app x)
        exact hμ.trans hptwi
      have hsnd : (((e.app ⟨b⟩).toFunctor.obj x).snd) = y.snd :=
        congrArg (fun w : b.unop ⟶ V => ULift.up (Discrete.mk w)) hvx
      exact ⟨x, ⟨CategoricalPullback.mkIso (Iso.refl _) (eqToIso hsnd) (hhom _ _)⟩⟩
    have hβ : ∀ {x y : ((twoFibreProductStack oi oj).toSchPseudofunctor.obj ⟨b⟩)}
        (α : x.fst ⟶ y.fst),
        ∃ β : x.snd ⟶ y.snd,
          x.iso.hom ≫ ((oj).app ⟨b⟩).toFunctor.map β =
            ((oi).app ⟨b⟩).toFunctor.map α ≫ y.iso.hom ∧
          ∀ β' : x.snd ⟶ y.snd,
            x.iso.hom ≫ ((oj).app ⟨b⟩).toFunctor.map β' =
              ((oi).app ⟨b⟩).toFunctor.map α ≫ y.iso.hom → β' = β := by
      intro x y α
      let tx : StackInGroupoids.Hom (schemeStack b.unop) D :=
        ((TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv b.unop Oi).inverse.obj
          x.fst).vcomp oi
      obtain ⟨R, Z, eZ, p, hpZ, hpopen⟩ := hopenj b.unop tx
      let αiso : (((oi).app ⟨b⟩).toFunctor.obj x.fst) ≅
          (((oi).app ⟨b⟩).toFunctor.obj y.fst) :=
        asIso (((oi).app ⟨b⟩).toFunctor.map α)
      have htxiso : ((tx).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 b.unop))) ≅
          ((oi).app ⟨b⟩).toFunctor.obj x.fst :=
        ((oi).app ⟨b⟩).toFunctor.mapIso
          ((TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv b.unop Oi).counitIso.app
            x.fst)
      let cx : CategoricalPullback (((oj).app ⟨b⟩).toFunctor) (((tx).app ⟨b⟩).toFunctor) :=
        ⟨x.snd, ULift.up (Discrete.mk (𝟙 b.unop)), x.iso.symm ≪≫ htxiso.symm⟩
      let cy : CategoricalPullback (((oj).app ⟨b⟩).toFunctor) (((tx).app ⟨b⟩).toFunctor) :=
        ⟨y.snd, ULift.up (Discrete.mk (𝟙 b.unop)),
          y.iso.symm ≪≫ αiso.symm ≪≫ htxiso.symm⟩
      have hsec : ∀ c : CategoricalPullback (((oj).app ⟨b⟩).toFunctor)
            (((tx).app ⟨b⟩).toFunctor),
          c.snd = ULift.up (Discrete.mk (𝟙 b.unop)) →
          (eZ.inv.app b (R.pointOf c)) ≫ p = 𝟙 b.unop := by
        intro c hc
        obtain ⟨hiso⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf c)) (d := c)).mp (by
          rw [R.pointOf_objOf])
        have hbase : R.toBase.app b (R.pointOf c) = 𝟙 b.unop := by
          rw [R.toBase_app]
          have h2 := hom_eq (yoneda.obj b.unop) hiso.hom.snd
          rw [hc] at h2
          exact h2
        calc (eZ.inv.app b (R.pointOf c)) ≫ p
            = (yoneda.map p).app b (eZ.inv.app b (R.pointOf c)) := rfl
          _ = R.toBase.app b (R.pointOf c) := by
              have h1 : eZ.hom.app b
                  (eZ.inv.app b (R.pointOf c)) = R.pointOf c := by simp
              rw [← hpZ]
              simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, h1]
          _ = 𝟙 b.unop := hbase
      have hsx := hsec cx rfl
      have hsy := hsec cy rfl
      have hseq : eZ.inv.app b (R.pointOf cx) =
          eZ.inv.app b (R.pointOf cy) := by
        haveI := hpopen
        exact (CategoryTheory.cancel_mono p).mp (hsx.trans hsy.symm)
      have hpt_eq : R.pointOf cx = R.pointOf cy := by
        have h2 := congrArg (eZ.hom.app b) hseq
        simpa using h2
      obtain ⟨ι⟩ := R.pointOf_eq_iff.mp hpt_eq
      have hw : ((oj).app ⟨b⟩).toFunctor.map ι.hom.fst ≫ cy.iso.hom =
          cx.iso.hom ≫ ((tx).app ⟨b⟩).toFunctor.map ι.hom.snd := ι.hom.w
      have hsndid : ι.hom.snd = 𝟙 _ := hhom _ _
      rw [hsndid, CategoryTheory.Functor.map_id, Category.comp_id] at hw
      have hβeq : ((oj).app ⟨b⟩).toFunctor.map ι.hom.fst =
          x.iso.inv ≫ αiso.hom ≫ y.iso.hom := by
        have h1 : ((oj).app ⟨b⟩).toFunctor.map ι.hom.fst = cx.iso.hom ≫ cy.iso.inv := by
          rw [Iso.eq_comp_inv]
          exact hw
        rw [h1]
        simp [cx, cy, Category.assoc]
      refine ⟨ι.hom.fst, ?_, ?_⟩
      · simp only [hβeq, αiso, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, asIso_hom]
      · intro β' hβ'
        have hβ'eq : ((oj).app ⟨b⟩).toFunctor.map β' =
            x.iso.inv ≫ αiso.hom ≫ y.iso.hom := by
          apply (cancel_epi x.iso.hom).mp
          rw [hβ']
          simp only [αiso, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, asIso_hom]
        let ι' : cx ⟶ cy := ⟨β', 𝟙 _, by
          simp only [CategoryTheory.Functor.map_id, Category.comp_id]
          rw [hβ'eq]
          simp [cx, cy, Category.assoc]⟩
        haveI := R.isEquivalence b
        have hinv : ((R.equiv b).inv).map ι.hom = ((R.equiv b).inv).map ι' := by
          have hsub : ∀ {P Q : ULift (Discrete (R.space.obj b))} (u v : P ⟶ Q),
              u = v := by
            intro P Q u v
            obtain ⟨u⟩ := u
            obtain ⟨v⟩ := v
            congr
          exact hsub _ _
        haveI : ((R.equiv b).inv).Faithful := inferInstance
        have hιeq : ι.hom = ι' := ((R.equiv b).inv).map_injective hinv
        exact (congrArg CategoricalPullback.Hom.fst hιeq).symm
    haveI hfull : ((e.app ⟨b⟩).toFunctor).Full := by
      constructor
      intro x y φ'
      obtain ⟨β, hβcompat, -⟩ := hβ φ'.fst
      refine ⟨⟨φ'.fst, β, hβcompat.symm⟩, ?_⟩
      apply CategoricalPullback.hom_ext
      · rfl
      · exact hhom _ _
    haveI hfaith : ((e.app ⟨b⟩).toFunctor).Faithful := by
      constructor
      intro x y φ₁ φ₂ hmap
      have hα : φ₁.fst = φ₂.fst := congrArg (fun φ => φ.fst) hmap
      obtain ⟨β, -, hβuniq⟩ := hβ φ₁.fst
      have hβ1 : φ₁.snd = β := hβuniq φ₁.snd φ₁.w.symm
      have hβ2 : φ₂.snd = β := hβuniq φ₂.snd (by rw [← φ₂.w, hα])
      apply CategoricalPullback.hom_ext
      · exact hα
      · rw [hβ1, hβ2]
    exact { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }
  · exact ⟨(TauCeti.Stack.twoFiberProduct.liftCompSnd wi β
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} oi oj) wV cell).hom.as⟩

end HodgeAtoms.Stack
