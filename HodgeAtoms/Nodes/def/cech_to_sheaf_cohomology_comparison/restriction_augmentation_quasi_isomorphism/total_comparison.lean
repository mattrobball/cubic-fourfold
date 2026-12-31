module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.restriction_augmentation
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import Mathlib.Algebra.Category.Grp.Abelian
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.opposite_total_degreewise_iso
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.opposite_total_differential
import HodgeAtoms.Blueprint.Attr

@[expose] public section
open CategoryTheory TopologicalSpace CategoryTheory.Limits
universe u v w
namespace HodgeAtoms
/-- If each row of the Čech bicomplex is augmented by a quasi-isomorphism, the induced augmentation into its first-quadrant total complex is a quasi-isomorphism. -/
@[blueprint "def.cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.total_comparison"]
theorem restrictionAugmentationHomologyIsoOfRows
    (X : TopCat.{u}) (A : Type v) (U : A → Opens X)
    (I : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max v w}) ℕ)
    (h : ∀ q, QuasiIso (TauCeti.CategoryTheory.cechAugmentation U isTerminalTop (I.X q).obj))
    (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (restrictionAugmentation X A U I) n) := by
  classical
  let P := CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{max v w}
  let K₀ : HomologicalComplex₂ AddCommGrpCat.{max v w}
      (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    ((P ⋙ CategoryTheory.cechComplexFunctor U).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I
  let K := K₀.flip
  let Kopp : HomologicalComplex₂ AddCommGrpCat.{max v w}ᵒᵖ
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
    ((HomologicalComplex.opFunctor AddCommGrpCat.{max v w} (ComplexShape.up ℕ)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj K.op
  let S : CochainComplex AddCommGrpCat.{max v w} ℕ :=
    (((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
      AddCommGrpCat.{max v w}).obj (Opposite.op ⊤)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I
  let τ (q : ℕ) := TauCeti.CategoryTheory.cechAugmentation U isTerminalTop
    (I.X q).obj
  let hmap : S ⟶ K.X 0 := {
    f := fun q => (τ q).f 0
    comm' := by
      intro i j hij
      have hn := TauCeti.CategoryTheory.cechAugmentation_naturality (U := U)
        (hT := isTerminalTop) (P := P.obj (I.X i)) (Q := P.obj (I.X j))
        (α := P.map (I.d i j))
      have hnf := congrArg (fun f => f.f 0) hn
      simpa [K, K₀, S, P, τ] using hnf }
  let E : ChainComplex AddCommGrpCat.{max v w}ᵒᵖ ℕ := S.op
  let Fop := HomologicalComplex.opFunctor AddCommGrpCat.{max v w} (ComplexShape.up ℕ)
  let ε : Kopp.X 0 ⟶ E := Fop.map hmap.op
  have hzero : hmap ≫ K.d 0 1 = 0 := by
    apply HomologicalComplex.hom_ext
    intro q
    change (τ q).f 0 ≫ ((cechComplexFunctor U).obj (P.obj (I.X q))).d 0 1 = 0
    have hq := (τ q).comm' 0 1 (by decide)
    change (τ q).f 0 ≫ ((cechComplexFunctor U).obj (P.obj (I.X q))).d 0 1 =
      ((CochainComplex.single₀ AddCommGrpCat).obj
        ((I.X q).obj.obj (Opposite.op ⊤))).d 0 1 ≫ (τ q).f 1 at hq
    rw [show ((CochainComplex.single₀ AddCommGrpCat).obj
        ((I.X q).obj.obj (Opposite.op ⊤))).d 0 1 = 0 by rfl, zero_comp] at hq
    exact hq
  have hzero' : (K.d 0 1).op ≫ hmap.op = 0 := by
    apply Quiver.Hom.unop_inj
    simpa using hzero
  have hε : Kopp.d 1 0 ≫ ε = 0 := by
    have h := congrArg Fop.map hzero'
    simpa [Kopp, ε, Fop] using h
  let φ : Kopp ⟶ (HomologicalComplex.single
      (HomologicalComplex AddCommGrpCat.{max v w}ᵒᵖ (ComplexShape.down ℕ))
      (ComplexShape.down ℕ) 0).obj E :=
    HomologicalComplex.mkHomToSingle ε (fun i hi => by
      rcases i with _ | i
      · simp [ComplexShape.down] at hi
      · cases i with
        | zero => exact hε
        | succ i => simp [ComplexShape.down] at hi)
  have hφ : ∀ q, QuasiIso (((HomologicalComplex.eval AddCommGrpCat.{max v w}ᵒᵖ
      (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).map φ) := by
    intro q
    let ev := (HomologicalComplex.eval AddCommGrpCat.{max v w}ᵒᵖ
      (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)
    let L := (HomologicalComplex.single (HomologicalComplex AddCommGrpCat.{max v w}ᵒᵖ
      (ComplexShape.down ℕ)) (ComplexShape.down ℕ) 0).obj E
    let M := (CochainComplex.single₀ AddCommGrpCat).obj ((I.X q).obj.obj (Opposite.op ⊤))
    let e (p : ℕ) : ((ev.obj L).X p) ≅ (Fop.obj (Opposite.op M)).X p := by
      cases p with
      | zero => exact Iso.refl _
      | succ p =>
        have hL : IsZero (L.X (p + 1)) :=
          HomologicalComplex.isZero_single_obj_X _ 0 E _ (Nat.succ_ne_zero p)
        have hM : IsZero (M.X (p + 1)) :=
          HomologicalComplex.isZero_single_obj_X _ 0 _ _ (Nat.succ_ne_zero p)
        exact ((HomologicalComplex.eval _ _ q).map_isZero hL).iso hM.op
    let eL : ev.obj L ≅ Fop.obj (Opposite.op M) :=
      HomologicalComplex.Hom.isoOfComponents e (by
        intro i j hij
        change (e i).hom ≫ Quiver.Hom.op (0 : _ ⟶ _) = 0 ≫ (e j).hom
        simp)
    have : QuasiIso (Fop.map (τ q).op) :=
      (HomologicalComplex.quasiIso_opFunctor_map_iff _).2 (h q)
    refine (quasiIso_iff_of_arrow_mk_iso (ev.map φ) (Fop.map (τ q).op) ?_).2 this
    refine Arrow.isoMk (Iso.refl _) eL ?_
    apply HomologicalComplex.hom_ext
    intro p
    cases p with
    | zero =>
      simp [eL, e, ev, φ, ε, Fop, hmap]
      exact (Category.comp_id _).symm
    | succ p =>
      have hM : IsZero (M.X (p + 1)) :=
        HomologicalComplex.isZero_single_obj_X _ 0 _ _ (Nat.succ_ne_zero p)
      exact hM.op.eq_of_tgt _ _
  have htotalOpp : QuasiIso (Kopp.totalAugmentation ε hε) := by
    apply HomologicalComplex₂.quasiIso_totalAugmentation_of_rows_of_quasiIso φ hφ (𝟙 E) hε
    simp [φ]
  let := siteCechTotalComplexShape
  let T := K.total (ComplexShape.up ℕ)
  let f : S ⟶ T := restrictionAugmentation X A U I
  have hf (q : ℕ) : f.f q =
      hmap.f q ≫ K.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) := by
    change (Limits.Pi.lift fun t : Fin 1 → A =>
      (P.obj (I.X q)).map
        (homOfLE (show (∏ᶜ fun j : Fin 1 => U (t j)) ≤ ⊤ from le_top)).op) ≫
          K.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) =
      (τ q).f 0 ≫ K.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)
    congr 1
    apply Limits.Pi.hom_ext
    intro t
    erw [Limits.limit.lift_π, TauCeti.CategoryTheory.cechAugmentation_f_zero_comp_π]
    exact congrArg _ (Subsingleton.elim _ _)
  have : HasFiniteBiproducts AddCommGrpCat.{max v w} :=
    HasFiniteBiproducts.of_hasFiniteCoproducts
  have hDiagonal := oppositeTotalDegreewiseIso K
  dsimp only at hDiagonal
  choose e hdiag hoff using hDiagonal
  let eTot : Kopp.total (ComplexShape.down ℕ) ≅ T.op :=
    HomologicalComplex.Hom.isoOfComponents e (oppositeTotalDifferential K e hdiag hoff)
  have hcompare : eTot.hom ≫ Fop.map f.op = Kopp.totalAugmentation ε hε := by
    apply HomologicalComplex.hom_ext
    intro m
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    change Kopp.ιTotal (ComplexShape.down ℕ) p q m hpq ≫ (e m).hom ≫ (f.f m).op =
      Kopp.ιTotal (ComplexShape.down ℕ) p q m hpq ≫ (Kopp.totalAugmentation ε hε).f m
    rw [hf, op_comp, ← Category.assoc (e m).hom,
      ← Category.assoc (Kopp.ιTotal (ComplexShape.down ℕ) p q m hpq)]
    cases p with
    | zero =>
      have heq : q = m := by simpa using hpq
      subst q
      rw [hdiag, Category.id_comp, Kopp.ιTotal_totalAugmentation_f_zero]; rfl
    | succ p =>
      rw [hoff _ _ _ _ _ _ _ (by simp), zero_comp, Kopp.ιTotal_totalAugmentation_f_succ]
  have hOpp : QuasiIso (eTot.hom ≫ Fop.map f.op) := hcompare.symm ▸ htotalOpp
  have htotal : QuasiIso f := (HomologicalComplex.quasiIso_opFunctor_map_iff _).1
    ((quasiIso_iff_comp_left eTot.hom _).1 hOpp)
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp htotal n)
end HodgeAtoms
