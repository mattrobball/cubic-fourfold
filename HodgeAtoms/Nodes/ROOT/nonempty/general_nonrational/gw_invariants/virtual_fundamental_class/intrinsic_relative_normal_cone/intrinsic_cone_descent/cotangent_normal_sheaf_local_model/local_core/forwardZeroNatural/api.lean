module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroGlue
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroGlue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι mapCompIso)
open HodgeAtoms.Cones
namespace HodgeAtoms.Stack.CotangentLocal
universe u
set_option backward.isDefEq.respectTransparency false in
theorem normalActionScaledArrow_zero {S : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X N π pX)
    {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
    let I := ι N.toSchPseudofunctor
    normalActionScaledArrow A f 0 ≫ (I y.base).map ((A.zeroIso y.base).hom.app y.fiber) =
      (I x.base).map (eqToHom (congrArg (fun s => (A.m x.base s).obj x.fiber)
        (map_zero f.base.appTop.hom))) ≫
      (I x.base).map ((A.zeroIso x.base).hom.app x.fiber) ≫
        (map A.zeroSection).map ((map π).map f) := by
  intro I
  let R := (N.toSchPseudofunctor.map f.base.op.toLoc).toFunctor
  let b := scalarActionPullbackAt π pX A.action f.base 0 (A.restrictSection f.base 0) y.fiber
  let E (t : Γ(x.base, ⊤)) := A.m x.base t
  have he := map_zero f.base.appTop.hom
  have hn : (E (f.base.appTop 0)).map f.fiber =
      eqToHom (congrArg (fun s => (E s).obj x.fiber) he) ≫ (E 0).map f.fiber ≫
        eqToHom (congrArg (fun s => (E s).obj (R.obj y.fiber)) he.symm) := by
    generalize f.base.appTop 0 = t at he ⊢
    subst t
    simp
  have hcomp : (map (π ≫ A.zeroSection)).map f =
      (map A.zeroSection).map ((map π).map f) := by
    have h := (mapCompIso π A.zeroSection).hom.naturality f
    simpa only [mapCompIso, NatIso.ofComponents_hom_app, eqToIso.hom, eqToHom_refl,
      Category.comp_id, Category.id_comp, Functor.comp_map] using h
  rw [← hcomp, ← Category.assoc, ← Functor.map_comp]
  rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  dsimp only
  rw [eqToHom_refl, Category.comp_id]
  have hc := A.coherence.2.2.2.2.2.2.2.2.1 f.base y.fiber
  have hz := (A.zeroIso x.base).hom.naturality f.fiber
  change ((E (f.base.appTop 0)).map f.fiber ≫ b) ≫ R.map ((A.zeroIso y.base).hom.app y.fiber) =
    (_ ≫ _) ≫ ((map (π ≫ A.zeroSection)).map f).fiber
  rw [hn]
  simp only [Category.assoc]
  erw [hc, ← Category.assoc ((E 0).map f.fiber), hz, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem chartZeroUnitSquare
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P) {x y : P.CoGrothendieck} (f : x ⟶ y)
    (t : O.obj.obj (op y.base)) (s : O.obj.obj (op x.base))
    (e : s = O.obj.map f.base.op t) (ht : t = 0) (hs : s = 0) :
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {a b : LocallyDiscrete Dᵒᵖ} (g : a ⟶ b),
      (P.map g).toFunctor.Monoidal)
    let S (w : P.CoGrothendieck) (a : O.obj.obj (op w.base)) : P.CoGrothendieck :=
      ⟨w.base, (L.scalar w.base a).obj w.fiber⟩
    normalPicardScaledArrowFrom L f t s e ≫ eqToHom (congrArg (S y) ht) ≫
      (ι P y.base).map ((L.scalarZero y.base).hom.app y.fiber) =
    eqToHom (congrArg (S x) hs) ≫ (ι P x.base).map ((L.scalarZero x.base).hom.app x.fiber) ≫
      (⟨f.base, Functor.LaxMonoidal.ε (P.map f.base.op.toLoc).toFunctor⟩ :
        (ι P x.base).obj (𝟙_ (P.obj ⟨op x.base⟩)) ⟶
        (ι P y.base).obj (𝟙_ (P.obj ⟨op y.base⟩))) := by
  intro S
  subst t
  subst s
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
  exact normalPicardScaledArrowFrom_zero L f

set_option backward.isDefEq.respectTransparency false in
theorem chartZeroScalarNaturality
    {Base : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (linearFlat : StructureSheafLinearPicardStack J O Pflat)
    (normalModel : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (normalScalar : ∀ (z : N.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
      O.obj.obj (op (normalModel.obj z).base))
    (normalScalarCmp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := normalModel.obj z
      normalModel.obj ⟨z.base, (action.m z.base s).obj z.fiber⟩ ≅
        ⟨y.base, (linearFlat.scalar y.base (normalScalar z s)).obj y.fiber⟩)
    (normalZeroCmp : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
      let y := normalModel.obj z
      letI := linearFlat.monoidal y.base
      normalModel.obj ⟨z.base, (action.zeroSection.app ⟨op z.base⟩).toFunctor.obj
          ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
        ⟨y.base, 𝟙_ (Pflat.obj ⟨op y.base⟩)⟩)
    (hz : normalScalarZeroEquation action linearFlat normalModel normalScalar normalScalarCmp normalZeroCmp)
    (hr : normalScalarRestrictionEquation action linearFlat normalModel normalScalar normalScalarCmp)
    {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
    letI := linearFlat.monoidal
    letI := (linearFlat.restrictionMonoidal : ∀ {a b : LocallyDiscrete Cᵒᵖ} (g : a ⟶ b),
      (Pflat.map g).toFunctor.Monoidal)
    let e := normalModel.map f
    normalModel.map ((map action.zeroSection).map ((map π).map f)) ≫ (normalZeroCmp y).hom =
      (normalZeroCmp x).hom ≫
        (⟨e.base, Functor.LaxMonoidal.ε (Pflat.map e.base.op.toLoc).toFunctor⟩ :
          (ι Pflat (normalModel.obj x).base).obj (𝟙_ _) ⟶
          (ι Pflat (normalModel.obj y).base).obj (𝟙_ _)) := by
  intro e
  letI := linearFlat.monoidal
  letI := (linearFlat.restrictionMonoidal : ∀ {a b : LocallyDiscrete Cᵒᵖ} (g : a ⟶ b),
      (Pflat.map g).toFunctor.Monoidal)
  let I := ι N.toSchPseudofunctor
  let u (z : N.toSchPseudofunctor.CoGrothendieck) :=
    (I z.base).map ((action.zeroIso z.base).hom.app z.fiber)
  let k := (map action.zeroSection).map ((map π).map f)
  let m (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)) :
      N.toSchPseudofunctor.CoGrothendieck := ⟨z.base, (action.m z.base s).obj z.fiber⟩
  let E : (ι Pflat (normalModel.obj x).base).obj (𝟙_ _) ⟶
      (ι Pflat (normalModel.obj y).base).obj (𝟙_ _) :=
    ⟨e.base, Functor.LaxMonoidal.ε (Pflat.map e.base.op.toLoc).toFunctor⟩
  obtain ⟨hx, hx'⟩ := hz x
  obtain ⟨hy, hy'⟩ := hz y
  obtain ⟨h, h'⟩ := hr f 0
  suffices ∀ (s : Γ(x.base, ⊤)) (hs : s = 0)
      (b : m x s ⟶ m y 0)
      (r : normalScalar x s = O.obj.map e.base.op (normalScalar y 0)),
      b ≫ u y = (I x.base).map (eqToHom (congrArg (fun t => (action.m x.base t).obj x.fiber) hs))
        ≫ u x ≫ k →
      normalModel.map b ≫ (normalScalarCmp y 0).hom =
        (normalScalarCmp x s).hom ≫ normalPicardScaledArrowFrom linearFlat e
          (normalScalar y 0) (normalScalar x s) r →
      normalModel.map k ≫ (normalZeroCmp y).hom = (normalZeroCmp x).hom ≫ E from
    this _ (map_zero f.base.appTop.hom) (normalActionScaledArrow action f 0) h
      (normalActionScaledArrow_zero action f) h'
  intro s hs b r hb hm
  subst s
  erw [eqToHom_refl, (I x.base).map_id, Category.id_comp] at hb
  have hv := chartZeroUnitSquare linearFlat e _ _ r hy hx
  apply (cancel_epi (normalModel.map (u x))).mp
  erw [← Category.assoc, ← normalModel.map_comp, ← hb, normalModel.map_comp, Category.assoc]
  erw [← hy', ← Category.assoc, hm, Category.assoc, hv, ← Category.assoc (normalModel.map (u x)), ← hx']
  simp only [Category.assoc]
  rfl

theorem chartZeroComparisonNatural {C D E B : Type*} [Category* C] [Category* D]
    [Category* E] [Category* B] (P : C ⥤ D) (F : D ⥤ E) (L : D ⥤ B) (R : B ⥤ E)
    (v : C ⥤ B) (β : ∀ i, v.obj i ≅ L.obj (P.obj i))
    (b : C → E) (d : ∀ i, F.obj (P.obj i) ≅ b i)
    (c : ∀ i, F.obj (P.obj i) ≅ R.obj (L.obj (P.obj i)))
    (hb : ∀ i, R.obj (v.obj i) = b i)
    (hc : ∀ i, HEq (d i).hom ((c i).hom ≫ R.map (β i).inv))
    (hβ : ∀ {i j} (f : i ⟶ j), v.map f ≫ (β j).hom = (β i).hom ≫ L.map (P.map f))
    (hn : ∀ {i j} (f : i ⟶ j), ∃ m : b i ⟶ b j,
      HEq (R.map (v.map f)) m ∧ F.map (P.map f) ≫ (d j).hom = (d i).hom ≫ m) :
    chartForwardZeroNaturality P F (L ⋙ R) c := by
  have aux {x y x' y' : B} {a a' b b' : E} (u : x ⟶ y) (u' : x' ⟶ y')
      (p : x ≅ x') (q : y ≅ y') (f : a ⟶ a') (g : a ⟶ b) (g' : a' ⟶ b')
      (i : a ⟶ R.obj x') (j : a' ⟶ R.obj y') (m : b ⟶ b')
      (hx : R.obj x = b) (hy : R.obj y = b')
      (hi : HEq g (i ≫ R.map p.inv)) (hj : HEq g' (j ≫ R.map q.inv))
      (h : u ≫ q.hom = p.hom ≫ u') (hm : HEq (R.map u) m) (hf : f ≫ g' = g ≫ m) :
      f ≫ j = i ≫ R.map u' := by
    subst b b'
    rw [eq_of_heq hi, eq_of_heq hj, ← eq_of_heq hm] at hf
    apply (cancel_mono (R.map q.inv)).mp
    rw [Category.assoc, hf, Category.assoc, Category.assoc, ← R.map_comp, ← R.map_comp]
    rw [show p.inv ≫ u = u' ≫ q.inv by
      apply (cancel_mono q.hom).mp
      rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]]
  intro i j f
  obtain ⟨m, hm, hf⟩ := hn f
  exact aux _ _ _ _ _ _ _ _ _ m (hb i) (hb j) (hc i) (hc j) (hβ f) hm hf

end HodgeAtoms.Stack.CotangentLocal
