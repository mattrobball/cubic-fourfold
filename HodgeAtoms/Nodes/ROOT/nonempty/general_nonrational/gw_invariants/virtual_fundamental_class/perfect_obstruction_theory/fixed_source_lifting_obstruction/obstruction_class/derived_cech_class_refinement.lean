module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_etale_class
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology.api.siteCechToSheafCohomology_canonicalExt
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic

public section

open CategoryTheory Limits Opposite

attribute [local instance] _root_.HodgeAtoms.siteCechTotalComplexShape
attribute [local instance]
  _root_.HodgeAtoms.instPreservesZeroMorphismsSheafAddCommGrpCatFunctorOppositeWithTerminalSiteCechPresheaf

namespace HodgeAtoms.PseudoTorsor

universe w' w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasFiniteProducts (WithTerminal C)] [HasSheafify J AddCommGrpCat.{max u v w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]
  {F : Sheaf J AddCommGrpCat.{max u v w}} {ι κ : Type (max u v w)}

omit [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})] in
/-- On the enlarged site, any Čech chain map agreeing with the refinement projections
carries the section-difference class of `s` to that of the restricted sections. -/
private lemma sectionDifferenceCechClass_refine_homologyMap
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (V : κ → C)
    (r : κ → ι) (φ : ∀ k, V k ⟶ U (r k))
    (s : ∀ i, P.sheaf.obj.obj (op (U i)))
    (rF : ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj
        (HodgeAtoms.siteCechPresheaf.obj F)) ⟶
      ((cechComplexFunctor (WithTerminal.incl.obj ∘ V)).obj
        (HodgeAtoms.siteCechPresheaf.obj F)))
    (hproj : ∀ (p : ℕ) (t : Fin (p + 1) → κ),
      rF.f p ≫ Limits.Pi.π _ t =
        Limits.Pi.π _ (r ∘ t) ≫ (HodgeAtoms.siteCechPresheaf.obj F).map
          (Limits.Pi.map (fun j => WithTerminal.incl.map (φ (t j)))).op) :
    HomologicalComplex.homologyMap rF 1
        ((P.withTerminal F).sectionDifferenceCechClass
          (WithTerminal.incl.obj ∘ U) s) =
      (P.withTerminal F).sectionDifferenceCechClass
        (WithTerminal.incl.obj ∘ V)
        (fun k => (P.withTerminal F).sheaf.obj.map
          (WithTerminal.incl.map (φ k)).op (s (r k))) := by
  -- The transport step, proved over an abstract site and pseudo-torsor.
  have htransport : ∀ {D : Type u} [Category.{v} D] [HasFiniteProducts D]
      {JD : GrothendieckTopology D} {FD : Sheaf JD AddCommGrpCat.{max u v w}}
      {ι' κ' : Type (max u v w)}
      (PD : PseudoTorsor ((abelianSheafToGrpSheaf JD).obj FD))
      (U' : ι' → D) (V' : κ' → D) (r' : κ' → ι') (φ' : ∀ k, V' k ⟶ U' (r' k))
      (s' : ∀ i, PD.sheaf.obj.obj (op (U' i)))
      (rF' : ((cechComplexFunctor U').obj FD.obj) ⟶ ((cechComplexFunctor V').obj FD.obj))
      (hproj' : ∀ (p : ℕ) (t : Fin (p + 1) → κ'),
        rF'.f p ≫ Limits.Pi.π _ t =
          Limits.Pi.π _ (r' ∘ t) ≫ FD.obj.map (Limits.Pi.map (fun j => φ' (t j))).op),
      HomologicalComplex.homologyMap rF' 1 (PD.sectionDifferenceCechClass U' s') =
        PD.sectionDifferenceCechClass V'
          (fun k => PD.sheaf.obj.map (φ' k).op (s' (r' k))) := by
    intro D _ _ JD FD ι' κ' PD U' V' r' φ' s' rF' hproj'
    -- The cocycle equation, by the projection formula and the refinement law.
    have hlaw' : (TauCeti.CategoryTheory.cechComplexMap FD.obj
          (⟨r', φ'⟩ : FormalCoproduct.mk _ V' ⟶ FormalCoproduct.mk _ U')).f 1
        (PD.sectionDifferenceCechCochain U' s') =
        PD.sectionDifferenceCechCochain V'
          (fun k => PD.sheaf.obj.map (φ' k).op (s' (r' k))) :=
      (PD.sectionDifferenceCechCochain_laws U' s').2.2 V' ⟨r', φ'⟩
    have hδ : rF'.f 1 (PD.sectionDifferenceCechCochain U' s') =
        PD.sectionDifferenceCechCochain V'
          (fun k => PD.sheaf.obj.map (φ' k).op (s' (r' k))) := by
      have pi_elem_ext {β : Type (max u v w)} (G : β → AddCommGrpCat.{max u v w})
          {x y : ↑(∏ᶜ G)} (h : ∀ b, Limits.Pi.π G b x = Limits.Pi.π G b y) : x = y := by
        apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective
        refine Limits.Pi.hom_ext _ _ fun b => ?_
        apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
        rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
          AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
          AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h]
      refine pi_elem_ext (fun t : Fin 2 → κ' =>
        FD.obj.obj (op (∏ᶜ fun j => V' (t j)))) fun t => ?_
      have e1 : Limits.Pi.π (fun t : Fin 2 → κ' =>
            FD.obj.obj (op (∏ᶜ fun j => V' (t j)))) t
          (rF'.f 1 (PD.sectionDifferenceCechCochain U' s')) =
          FD.obj.map (Limits.Pi.map (fun j => φ' (t j))).op
            (Limits.Pi.π (fun t : Fin 2 → ι' =>
              FD.obj.obj (op (∏ᶜ fun j => U' (t j)))) (r' ∘ t)
              (PD.sectionDifferenceCechCochain U' s')) := by
        erw [← ConcreteCategory.comp_apply, hproj' 1 t, ConcreteCategory.comp_apply]
      have e2 : Limits.Pi.π (fun t : Fin 2 → κ' =>
            FD.obj.obj (op (∏ᶜ fun j => V' (t j)))) t
            (PD.sectionDifferenceCechCochain V'
              (fun k => PD.sheaf.obj.map (φ' k).op (s' (r' k)))) =
          FD.obj.map (Limits.Pi.map (fun j => φ' (t j))).op
            (Limits.Pi.π (fun t : Fin 2 → ι' =>
              FD.obj.obj (op (∏ᶜ fun j => U' (t j)))) (r' ∘ t)
              (PD.sectionDifferenceCechCochain U' s')) := by
        erw [← hlaw', ← ConcreteCategory.comp_apply,
          TauCeti.CategoryTheory.cechComplexMap_f_π,
          ConcreteCategory.comp_apply]
      rw [e1, e2]
    -- The two cocycles are cycles, for the representatives of the two classes.
    have hδ0U : (((cechComplexFunctor U').obj FD.obj).d 1 2)
        (PD.sectionDifferenceCechCochain U' s') = 0 :=
      (PD.sectionDifferenceCechCochain_laws U' s').1
    have hδ0V : (((cechComplexFunctor V').obj FD.obj).d 1 2)
        (PD.sectionDifferenceCechCochain V'
          (fun k => PD.sheaf.obj.map (φ' k).op (s' (r' k)))) = 0 :=
      (PD.sectionDifferenceCechCochain_laws V' _).1
    have hkU : (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD.sectionDifferenceCechCochain U' s') ≫
        ((cechComplexFunctor U').obj FD.obj).d 1 2 = 0 := by
      apply ConcreteCategory.hom_ext
      intro x
      change (((cechComplexFunctor U').obj FD.obj).d 1 2)
        (((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD.sectionDifferenceCechCochain U' s')).hom x) = 0
      have hx : (((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD.sectionDifferenceCechCochain U' s')).hom x) =
          x.down • (PD.sectionDifferenceCechCochain U' s') :=
        AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_hom_apply _ _ x
      rw [hx, map_zsmul, hδ0U, zsmul_zero]
    have hkV : (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD.sectionDifferenceCechCochain V'
            (fun k => PD.sheaf.obj.map (φ' k).op (s' (r' k)))) ≫
        ((cechComplexFunctor V').obj FD.obj).d 1 2 = 0 := by
      apply ConcreteCategory.hom_ext
      intro x
      change (((cechComplexFunctor V').obj FD.obj).d 1 2)
        (((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD.sectionDifferenceCechCochain V'
            (fun k => PD.sheaf.obj.map (φ' k).op (s' (r' k))))).hom x) = 0
      have hx : (((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (PD.sectionDifferenceCechCochain V'
            (fun k => PD.sheaf.obj.map (φ' k).op (s' (r' k))))).hom x) =
          x.down • (PD.sectionDifferenceCechCochain V'
            (fun k => PD.sheaf.obj.map (φ' k).op (s' (r' k)))) :=
        AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_hom_apply _ _ x
      rw [hx, map_zsmul, hδ0V, zsmul_zero]
    -- Unpack the two classes as homology images of their cycles.
    have hclassU : PD.sectionDifferenceCechClass U' s' =
        AddCommGrpCat.uliftZMultiplesAddEquiv _
          ((((cechComplexFunctor U').obj FD.obj).liftCycles'
            ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
              (PD.sectionDifferenceCechCochain U' s')) 2 (by rfl) hkU ≫
            ((cechComplexFunctor U').obj FD.obj).homologyπ 1)) :=
      PD.sectionDifferenceCechClass_apply U' s'
    have hclassV : PD.sectionDifferenceCechClass V'
          (fun k => PD.sheaf.obj.map (φ' k).op (s' (r' k))) =
        AddCommGrpCat.uliftZMultiplesAddEquiv _
          ((((cechComplexFunctor V').obj FD.obj).liftCycles'
            ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
              (PD.sectionDifferenceCechCochain V'
                (fun k => PD.sheaf.obj.map (φ' k).op (s' (r' k))))) 2 (by rfl) hkV ≫
            ((cechComplexFunctor V').obj FD.obj).homologyπ 1)) :=
      PD.sectionDifferenceCechClass_apply V' _
    -- Transport along `rF'` by naturality, reducing to the cocycle equation.
    rw [hclassU, hclassV, ← AddCommGrpCat.uliftZMultiplesAddEquiv_comp]
    apply congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _)
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc]
    refine congrArg (· ≫ ((cechComplexFunctor V').obj FD.obj).homologyπ 1) ?_
    apply (cancel_mono (((cechComplexFunctor V').obj FD.obj).iCycles 1)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
      HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
    rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]
    exact hδ
  exact htransport (P.withTerminal F) (WithTerminal.incl.obj ∘ U)
    (WithTerminal.incl.obj ∘ V) r (fun k => WithTerminal.incl.map (φ k)) s rF hproj

omit [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})] in
/-- Total-complex refinement step: for a refinement of covering families, the total
complexes of the Čech bicomplexes of a fixed injective resolution are intertwined, for
both augmentations characterised by their component formulas. -/
private theorem siteCechTotalRefinement
    (U : ι → C) (V : κ → C) (r : κ → ι) (φ : ∀ k, V k ⟶ U (r k))
    (F : Sheaf J AddCommGrpCat.{max u v w}) (I : InjectiveResolution F) :
    let incl : C ⥤ WithTerminal C := WithTerminal.incl
    let extension := siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
    let DU := extension ⋙ cechComplexFunctor (incl.obj ∘ U)
    let DV := extension ⋙ cechComplexFunctor (incl.obj ∘ V)
    let BU := HomologicalComplex₂.flip
      ((DU.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
    let BV := HomologicalComplex₂.flip
      ((DV.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
    let S := ((Sheaf.Γ J AddCommGrpCat.{max u v w}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex
    let TotU := BU.total (ComplexShape.up ℕ)
    let TotV := BV.total (ComplexShape.up ℕ)
    let φref : FormalCoproduct.mk _ (incl.obj ∘ V) ⟶
        FormalCoproduct.mk _ (incl.obj ∘ U) :=
      ⟨r, fun k => incl.map (φ k)⟩
    let rF : DU.obj F ⟶ DV.obj F :=
      TauCeti.CategoryTheory.cechComplexMap (extension.obj F) φref
    ∃ t : TotU ⟶ TotV,
      (∀ (aU : S ⟶ TotU) (aV : S ⟶ TotV),
        (∀ q : ℕ, aU.f q =
          (Limits.Pi.lift fun s : Fin 1 → ι =>
            (extension.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((incl.obj ∘ U) ∘ s))).op) ≫
            BU.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) →
        (∀ q : ℕ, aV.f q =
          (Limits.Pi.lift fun s : Fin 1 → κ =>
            (extension.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from
                (∏ᶜ ((incl.obj ∘ V) ∘ s))).op) ≫
            BV.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) →
        aU ≫ t = aV) ∧
      (∀ (bU : DU.obj F ⟶ TotU) (bV : DV.obj F ⟶ TotV),
        (∀ p : ℕ, bU.f p =
          (DU.map (I.ι.f 0)).f p ≫
            BU.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) →
        (∀ p : ℕ, bV.f p =
          (DV.map (I.ι.f 0)).f p ≫
            BV.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) →
        bU ≫ t = rF ≫ bV) := by
  intro incl extension DU DV BU BV S TotU TotV φref rF
  let ψ : DU ⟶ DV :=
    { app := fun X => TauCeti.CategoryTheory.cechComplexMap (extension.obj X) φref
      naturality := by
        intro X Y α
        exact TauCeti.CategoryTheory.cechComplexMap_naturality _ _ φref }
  let φpre := (ψ.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex
  let φB := (HomologicalComplex₂.flipFunctor AddCommGrpCat.{max u v w}
    (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map φpre
  let t : TotU ⟶ TotV := HomologicalComplex₂.total.map φB (ComplexShape.up ℕ)
  have hφB : ∀ (p q : ℕ), (φB.f p).f q =
      (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f p := by
    intro p q
    show (((HomologicalComplex₂.flipFunctor AddCommGrpCat.{max u v w}
      (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map φpre).f p).f q = _
    rw [HomologicalComplex₂.flipFunctor_map_f_f]
    rfl
  refine ⟨t, ?_, ?_⟩
  · intro aU aV haU haV
    apply HomologicalComplex.hom_ext
    intro q
    have hι : BU.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) ≫ t.f q =
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f 0 ≫
          BV.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) := by
      rw [show t = HomologicalComplex₂.total.map φB (ComplexShape.up ℕ) from rfl,
        HomologicalComplex₂.ιTotal_map BU BV φB (ComplexShape.up ℕ) 0 q q (Nat.zero_add q),
        hφB 0 q]
    have hπ : (Limits.Pi.lift fun s : Fin 1 → ι =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ U) ∘ s))).op) ≫
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f 0 =
        (Limits.Pi.lift fun s : Fin 1 → κ =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V) ∘ s))).op) := by
      refine Limits.Pi.hom_ext _ _ fun s => ?_
      have hterm : (WithTerminal.starTerminal.from
            (∏ᶜ ((incl.obj ∘ U) ∘ (φref.f ∘ s)))).op ≫
          (Limits.Pi.map (fun j => φref.φ (s j))).op =
          (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V) ∘ s))).op := by
        rw [← op_comp]
        exact congrArg Quiver.Hom.op (WithTerminal.starTerminal.hom_ext _ _)
      trans (Limits.Pi.lift fun s : Fin 1 → ι =>
            (extension.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ U) ∘ s))).op) ≫
          ((TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f 0 ≫
            Limits.Pi.π _ s)
      · exact Category.assoc _ _ _
      trans (Limits.Pi.lift fun s : Fin 1 → ι =>
            (extension.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ U) ∘ s))).op) ≫
          (Limits.Pi.π _ (φref.f ∘ s) ≫
            (extension.obj (I.cocomplex.X q)).map
              (Limits.Pi.map (fun j => φref.φ (s j))).op)
      · exact congrArg _ (TauCeti.CategoryTheory.cechComplexMap_f_π
          (extension.obj (I.cocomplex.X q)) φref 0 s)
      trans ((Limits.Pi.lift fun s : Fin 1 → ι =>
            (extension.obj (I.cocomplex.X q)).map
              (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ U) ∘ s))).op) ≫
          Limits.Pi.π _ (φref.f ∘ s)) ≫
          (extension.obj (I.cocomplex.X q)).map
            (Limits.Pi.map (fun j => φref.φ (s j))).op
      · exact (Category.assoc _ _ _).symm
      trans (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ U) ∘ (φref.f ∘ s)))).op ≫
          (extension.obj (I.cocomplex.X q)).map
            (Limits.Pi.map (fun j => φref.φ (s j))).op
      · rw [Limits.Pi.lift_comp_π]
      trans (extension.obj (I.cocomplex.X q)).map
            ((WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ U) ∘ (φref.f ∘ s)))).op ≫
              (Limits.Pi.map (fun j => φref.φ (s j))).op)
      · exact ((extension.obj (I.cocomplex.X q)).map_comp _ _).symm
      trans (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V) ∘ s))).op
      · exact congrArg _ hterm
      · exact (Limits.Pi.lift_comp_π
          (fun s : Fin 1 → κ => (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V) ∘ s))).op) s).symm
    trans aU.f q ≫ t.f q
    · exact HomologicalComplex.comp_f _ _ _
    trans ((Limits.Pi.lift fun s : Fin 1 → ι =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ U) ∘ s))).op) ≫
        BU.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) ≫ t.f q
    · exact congrArg (· ≫ t.f q) (haU q)
    trans (Limits.Pi.lift fun s : Fin 1 → ι =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ U) ∘ s))).op) ≫
        (BU.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) ≫ t.f q)
    · exact Category.assoc _ _ _
    trans (Limits.Pi.lift fun s : Fin 1 → ι =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ U) ∘ s))).op) ≫
        ((TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f 0 ≫
          BV.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q))
    · exact congrArg _ hι
    trans ((Limits.Pi.lift fun s : Fin 1 → ι =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ U) ∘ s))).op) ≫
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X q)) φref).f 0) ≫
        BV.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)
    · exact (Category.assoc _ _ _).symm
    trans (Limits.Pi.lift fun s : Fin 1 → κ =>
          (extension.obj (I.cocomplex.X q)).map
            (WithTerminal.starTerminal.from (∏ᶜ ((incl.obj ∘ V) ∘ s))).op) ≫
        BV.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)
    · exact congrArg (· ≫ BV.ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q)) hπ
    · exact (haV q).symm
  · intro bU bV hbU hbV
    apply HomologicalComplex.hom_ext
    intro p
    have hnat : (DU.map (I.ι.f 0)).f p ≫
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X 0)) φref).f p =
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj F) φref).f p ≫
          (DV.map (I.ι.f 0)).f p :=
      congrArg (fun φ => φ.f p)
        (TauCeti.CategoryTheory.cechComplexMap_naturality (extension.obj F)
          (extension.map (I.ι.f 0)) φref)
    have hι : BU.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p) ≫ t.f p =
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X 0)) φref).f p ≫
          BV.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p) := by
      rw [show t = HomologicalComplex₂.total.map φB (ComplexShape.up ℕ) from rfl,
        HomologicalComplex₂.ιTotal_map BU BV φB (ComplexShape.up ℕ) p 0 p (Nat.add_zero p),
        hφB p 0]
    trans bU.f p ≫ t.f p
    · exact HomologicalComplex.comp_f _ _ _
    trans ((DU.map (I.ι.f 0)).f p ≫
        BU.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) ≫ t.f p
    · exact congrArg (· ≫ t.f p) (hbU p)
    trans (DU.map (I.ι.f 0)).f p ≫
        (BU.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p) ≫ t.f p)
    · exact Category.assoc _ _ _
    trans (DU.map (I.ι.f 0)).f p ≫
        ((TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X 0)) φref).f p ≫
          BV.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p))
    · exact congrArg _ hι
    trans ((DU.map (I.ι.f 0)).f p ≫
        (TauCeti.CategoryTheory.cechComplexMap (extension.obj (I.cocomplex.X 0)) φref).f p) ≫
        BV.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)
    · exact (Category.assoc _ _ _).symm
    trans ((TauCeti.CategoryTheory.cechComplexMap (extension.obj F) φref).f p ≫
        (DV.map (I.ι.f 0)).f p) ≫
        BV.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)
    · exact congrArg (· ≫ BV.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)) hnat
    trans (TauCeti.CategoryTheory.cechComplexMap (extension.obj F) φref).f p ≫
        ((DV.map (I.ι.f 0)).f p ≫
          BV.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p))
    · exact Category.assoc _ _ _
    trans rF.f p ≫ ((DV.map (I.ι.f 0)).f p ≫
        BV.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p))
    · exact rfl
    · rw [HomologicalComplex.comp_f, hbV p]

/-- Compatibility of the site Čech-to-sheaf comparison with refinement of covering
families, as additive homomorphisms. -/
private lemma siteCechToSheafCohomology_refine_homologyMap
    (U : ι → C) (V : κ → C) (hU : J.CoversTop U) (hV : J.CoversTop V)
    (r : κ → ι) (φ : ∀ k, V k ⟶ U (r k)) (n : ℕ) :
    (HodgeAtoms.siteCechToSheafCohomology.{w', w} V hV F n).comp
        (HomologicalComplex.homologyMap
          (TauCeti.CategoryTheory.cechComplexMap (HodgeAtoms.siteCechPresheaf.obj F)
            (⟨r, fun k => WithTerminal.incl.map (φ k)⟩ :
              FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ V) ⟶
                FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ U))) n).hom =
      HodgeAtoms.siteCechToSheafCohomology.{w', w} U hU F n := by
  classical
  let I : InjectiveResolution F := injectiveResolution F
  let augU := HodgeAtoms.siteCechTotalAugmentations U hU F I
  let aU := augU.choose
  let bU := augU.choose_spec.choose
  have haU := augU.choose_spec.choose_spec.1
  have hbU := augU.choose_spec.choose_spec.2.1
  have hqU : QuasiIso aU := augU.choose_spec.choose_spec.2.2
  let augV := HodgeAtoms.siteCechTotalAugmentations V hV F I
  let aV := augV.choose
  let bV := augV.choose_spec.choose
  have haV := augV.choose_spec.choose_spec.1
  have hbV := augV.choose_spec.choose_spec.2.1
  have hqV : QuasiIso aV := augV.choose_spec.choose_spec.2.2
  letI : QuasiIso aU := hqU
  letI : QuasiIso aV := hqV
  obtain ⟨t, ht_a, ht_b⟩ := siteCechTotalRefinement U V r φ F I
  have hta : aU ≫ t = aV := ht_a aU aV haU haV
  have htb : bU ≫ t =
      TauCeti.CategoryTheory.cechComplexMap (HodgeAtoms.siteCechPresheaf.obj F)
          (⟨r, fun k => WithTerminal.incl.map (φ k)⟩ :
            FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ V) ⟶
              FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ U)) ≫ bV :=
    ht_b bU bV hbU hbV
  have hhom : HomologicalComplex.homologyMap aU n ≫ HomologicalComplex.homologyMap t n =
      HomologicalComplex.homologyMap aV n := by
    rw [← HomologicalComplex.homologyMap_comp, hta]
  have eV : HomologicalComplex.homologyMap aV n ≫
      (asIso (HomologicalComplex.homologyMap aV n)).inv = 𝟙 _ :=
    Iso.hom_inv_id (asIso (HomologicalComplex.homologyMap aV n))
  have eU : HomologicalComplex.homologyMap aU n ≫
      (asIso (HomologicalComplex.homologyMap aU n)).inv = 𝟙 _ :=
    Iso.hom_inv_id (asIso (HomologicalComplex.homologyMap aU n))
  have hinv : HomologicalComplex.homologyMap t n ≫
        (asIso (HomologicalComplex.homologyMap aV n)).inv =
      (asIso (HomologicalComplex.homologyMap aU n)).inv := by
    apply (cancel_epi (HomologicalComplex.homologyMap aU n)).mp
    calc HomologicalComplex.homologyMap aU n ≫
          (HomologicalComplex.homologyMap t n ≫
            (asIso (HomologicalComplex.homologyMap aV n)).inv)
        = (HomologicalComplex.homologyMap aU n ≫ HomologicalComplex.homologyMap t n) ≫
            (asIso (HomologicalComplex.homologyMap aV n)).inv := (Category.assoc _ _ _).symm
      _ = HomologicalComplex.homologyMap aV n ≫
            (asIso (HomologicalComplex.homologyMap aV n)).inv := congrArg (· ≫ _) hhom
      _ = 𝟙 _ := eV
      _ = HomologicalComplex.homologyMap aU n ≫
            (asIso (HomologicalComplex.homologyMap aU n)).inv := eU.symm
  have hmap : HomologicalComplex.homologyMap
        (TauCeti.CategoryTheory.cechComplexMap (HodgeAtoms.siteCechPresheaf.obj F)
          (⟨r, fun k => WithTerminal.incl.map (φ k)⟩ :
            FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ V) ⟶
              FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ U))) n ≫
        HomologicalComplex.homologyMap bV n =
      HomologicalComplex.homologyMap bU n ≫ HomologicalComplex.homologyMap t n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, ← htb]
  let Z := (constantSheaf J AddCommGrpCat.{max u v w}).obj
    (AddCommGrpCat.of (ULift.{max u v w} ℤ))
  let eExt := I.homologyLinearCoyonedaEquiv (k := ℤ) (X := Z) n
  let eExtAdd : (I.linearCoyonedaComplex ℤ Z).homology n ≃+ Sheaf.H F n :=
    { toEquiv := eExt.toEquiv
      map_add' := eExt.map_add }
  let hS := (HodgeAtoms.siteGlobalSectionsHomologyIso.{w} (J := J) I.cocomplex n).hom
  have hUform : HodgeAtoms.siteCechToSheafCohomology.{w', w} U hU F n =
      eExtAdd.toAddMonoidHom.comp
        (HomologicalComplex.homologyMap bU n ≫
          (asIso (HomologicalComplex.homologyMap aU n)).inv ≫ hS).hom :=
    HodgeAtoms.siteCechToSheafCohomology_canonicalExt U hU F n
  have hVform : HodgeAtoms.siteCechToSheafCohomology.{w', w} V hV F n =
      eExtAdd.toAddMonoidHom.comp
        (HomologicalComplex.homologyMap bV n ≫
          (asIso (HomologicalComplex.homologyMap aV n)).inv ≫ hS).hom :=
    HodgeAtoms.siteCechToSheafCohomology_canonicalExt V hV F n
  have e1 : ∀ x, (HomologicalComplex.homologyMap bV n).hom
        ((HomologicalComplex.homologyMap
          (TauCeti.CategoryTheory.cechComplexMap (HodgeAtoms.siteCechPresheaf.obj F)
            (⟨r, fun k => WithTerminal.incl.map (φ k)⟩ :
              FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ V) ⟶
                FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ U))) n).hom x) =
      (HomologicalComplex.homologyMap t n).hom ((HomologicalComplex.homologyMap bU n).hom x) := by
    intro x
    have h := ConcreteCategory.congr_hom hmap x
    simpa only [ConcreteCategory.comp_apply] using h
  have e2 : ∀ y, ((asIso (HomologicalComplex.homologyMap aV n)).inv).hom
        ((HomologicalComplex.homologyMap t n).hom y) =
      ((asIso (HomologicalComplex.homologyMap aU n)).inv).hom y := by
    intro y
    have h := ConcreteCategory.congr_hom hinv y
    simpa only [ConcreteCategory.comp_apply] using h
  apply AddMonoidHom.ext
  intro x
  have hxV : HodgeAtoms.siteCechToSheafCohomology.{w', w} V hV F n
        ((HomologicalComplex.homologyMap
          (TauCeti.CategoryTheory.cechComplexMap (HodgeAtoms.siteCechPresheaf.obj F)
            (⟨r, fun k => WithTerminal.incl.map (φ k)⟩ :
              FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ V) ⟶
                FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ U))) n).hom x) =
      eExtAdd.toAddMonoidHom
        (hS.hom (((asIso (HomologicalComplex.homologyMap aV n)).inv).hom
          ((HomologicalComplex.homologyMap bV n).hom
            ((HomologicalComplex.homologyMap
              (TauCeti.CategoryTheory.cechComplexMap (HodgeAtoms.siteCechPresheaf.obj F)
                (⟨r, fun k => WithTerminal.incl.map (φ k)⟩ :
                  FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ V) ⟶
                    FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ U))) n).hom x)))) := by
    have h := DFunLike.congr_fun hVform
      ((HomologicalComplex.homologyMap
        (TauCeti.CategoryTheory.cechComplexMap (HodgeAtoms.siteCechPresheaf.obj F)
          (⟨r, fun k => WithTerminal.incl.map (φ k)⟩ :
            FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ V) ⟶
              FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ U))) n).hom x)
    simpa only [AddMonoidHom.comp_apply, ConcreteCategory.comp_apply] using h
  have hxU : HodgeAtoms.siteCechToSheafCohomology.{w', w} U hU F n x =
      eExtAdd.toAddMonoidHom
        (hS.hom (((asIso (HomologicalComplex.homologyMap aU n)).inv).hom
          ((HomologicalComplex.homologyMap bU n).hom x))) := by
    have h := DFunLike.congr_fun hUform x
    simpa only [AddMonoidHom.comp_apply, ConcreteCategory.comp_apply] using h
  simp only [AddMonoidHom.comp_apply]
  rw [hxV, e1 x, e2, ← hxU]

/-- A section-difference class maps to the same derived cohomology class after restricting
the family and its sections along a refinement. -/
@[blueprint "derived_cech_class_refinement"]
theorem derivedCechClass_refine
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (V : κ → C) (hU : J.CoversTop U) (hV : J.CoversTop V)
    (r : κ → ι) (φ : ∀ k, V k ⟶ U (r k))
    (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    derivedCechClass P U hU s =
      derivedCechClass P V hV (fun k => P.sheaf.obj.map (φ k).op (s (r k))) := by
  let φref : FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ V) ⟶
      FormalCoproduct.mk _ (WithTerminal.incl.obj ∘ U) :=
    ⟨r, fun k => WithTerminal.incl.map (φ k)⟩
  let rF := TauCeti.CategoryTheory.cechComplexMap (HodgeAtoms.siteCechPresheaf.obj F) φref
  have hproj : ∀ (p : ℕ) (t : Fin (p + 1) → κ), rF.f p ≫ Limits.Pi.π _ t =
      Limits.Pi.π _ (r ∘ t) ≫ (HodgeAtoms.siteCechPresheaf.obj F).map
        (Limits.Pi.map (fun j => WithTerminal.incl.map (φ (t j)))).op :=
    fun p t => TauCeti.CategoryTheory.cechComplexMap_f_π _ φref p t
  have htrans := sectionDifferenceCechClass_refine_homologyMap P U V r
    (fun k => WithTerminal.incl.map (φ k)) s rF hproj
  have hcomp := siteCechToSheafCohomology_refine_homologyMap (F := F) U V hU hV r φ 1
  have h := DFunLike.congr_fun hcomp
    ((P.withTerminal F).sectionDifferenceCechClass (WithTerminal.incl.obj ∘ U) s)
  simp only [AddMonoidHom.comp_apply] at h
  change HodgeAtoms.siteCechToSheafCohomology.{w', w} U hU F 1
        ((P.withTerminal F).sectionDifferenceCechClass (WithTerminal.incl.obj ∘ U) s) =
      HodgeAtoms.siteCechToSheafCohomology.{w', w} V hV F 1
        ((P.withTerminal F).sectionDifferenceCechClass (WithTerminal.incl.obj ∘ V)
          (fun k => (P.withTerminal F).sheaf.obj.map
            (WithTerminal.incl.map (φ k)).op (s (r k))))
  exact h.symm.trans (congrArg _ htrans)

end HodgeAtoms.PseudoTorsor
