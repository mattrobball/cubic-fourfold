module

public meta import HodgeAtoms.Blueprint.Attr

public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Fibrewise
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- Given two maps of stacks over `M`, with target data over an equivalent total category
of `Ecal` and an equivalence `model` to a common category `S` over `B0`, and a fully
faithful comparison `bc` of the total category of `M` to `B0`, the equivalence `Psi0` on the
total category of `W` gives an equivalence `w : W → Ecal`, an isomorphism `tau` comparing
`map w.hom` with `Psi0` over the model, and a cell `w.hom ≫ p ≅ pW ≫ g` whose base parts
account for the comparison isomorphisms. -/
theorem exists_ambient_equivalence {W X Ecal M : StackInGroupoids.{0}}
    (pW : StackInGroupoids.Hom W X) (g : StackInGroupoids.Hom X M)
    (p : StackInGroupoids.Hom Ecal M)
    {S : Type*} [Category* S] {B0 : Type*} [Category* B0]
    (π : S ⥤ B0)
    (bc : M.toSchPseudofunctor.CoGrothendieck ⥤ B0) (hbc : bc.FullyFaithful)
    (Psi0 : W.toSchPseudofunctor.CoGrothendieck ≌ S)
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ S)
    (hModel : model.functor ⋙ π ≅ Pseudofunctor.CoGrothendieck.map p ⋙ bc)
    (hPsi : Psi0.functor ⋙ π ≅
      Pseudofunctor.CoGrothendieck.map pW ⋙ (Pseudofunctor.CoGrothendieck.map g ⋙ bc)) :
    ∃ (w : Bicategory.Equivalence W.toSchPseudofunctor Ecal.toSchPseudofunctor)
      (tau : Pseudofunctor.CoGrothendieck.map w.hom ⋙ model.functor ≅ Psi0.functor)
      (cell : w.hom ≫ p ≅ pW ≫ g),
      ∀ y : W.toSchPseudofunctor.CoGrothendieck,
        π.map (tau.hom.app y) ≫ hPsi.hom.app y =
          hModel.hom.app ((Pseudofunctor.CoGrothendieck.map w.hom).obj y) ≫
            bc.map (totalModificationComponent cell y).hom := by
  let Ψ : W.toSchPseudofunctor.CoGrothendieck ⥤ Ecal.toSchPseudofunctor.CoGrothendieck :=
    Psi0.functor ⋙ model.inverse
  let hModelInv : model.inverse ⋙ (Pseudofunctor.CoGrothendieck.map p ⋙ bc) ≅
      model.inverse ⋙ (model.functor ⋙ π) :=
    (Functor.isoWhiskerLeft model.inverse hModel).symm
  let hCounitπ : model.inverse ⋙ (model.functor ⋙ π) ≅ π :=
    Functor.isoWhiskerRight model.counitIso π
  let hMid : (Ψ ⋙ Pseudofunctor.CoGrothendieck.map p) ⋙ bc ≅ Psi0.functor ⋙ π :=
    Functor.isoWhiskerLeft Psi0.functor (hModelInv ≪≫ hCounitπ)
  let ζBas : (Ψ ⋙ Pseudofunctor.CoGrothendieck.map p) ⋙ bc ≅
      Pseudofunctor.CoGrothendieck.map (pW ≫ g) ⋙ bc :=
    hMid ≪≫ hPsi ≪≫
      (Functor.associator (Pseudofunctor.CoGrothendieck.map pW)
        (Pseudofunctor.CoGrothendieck.map g) bc).symm ≪≫
      eqToIso (congrArg (fun K => K ⋙ bc)
        (Pseudofunctor.CoGrothendieck.map_comp_eq pW g)).symm
  let wff : ((Functor.whiskeringRight W.toSchPseudofunctor.CoGrothendieck
      M.toSchPseudofunctor.CoGrothendieck B0).obj bc).FullyFaithful :=
    hbc.whiskeringRight W.toSchPseudofunctor.CoGrothendieck
  let ζ : Ψ ⋙ Pseudofunctor.CoGrothendieck.map p ≅
      Pseudofunctor.CoGrothendieck.map (pW ≫ g) :=
    wff.preimageIso ζBas
  have hζ_map : ∀ x, bc.map (ζ.hom.app x) = ζBas.hom.app x := by
    intro x
    simp [wff, ζ]
  let over : Ψ ⋙ Pseudofunctor.CoGrothendieck.forget Ecal.toSchPseudofunctor ≅
      Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor :=
    Functor.isoWhiskerRight ζ (Pseudofunctor.CoGrothendieck.forget M.toSchPseudofunctor)
  let w0 : W.toSchPseudofunctor ⟶ Ecal.toSchPseudofunctor :=
    HodgeAtoms.strongTransOfFibredFunctor
      (fun U => (inferInstance : IsGroupoid (Ecal.toSchPseudofunctor.obj ⟨U⟩))) Ψ over
  let e0 : Pseudofunctor.CoGrothendieck.map w0 ≅ Ψ :=
    HodgeAtoms.strongTransOfFibredFunctorIso
      (fun U => (inferInstance : IsGroupoid (Ecal.toSchPseudofunctor.obj ⟨U⟩))) Ψ over
  have he0_base : ∀ x, (Pseudofunctor.CoGrothendieck.forget Ecal.toSchPseudofunctor).map
      (e0.hom.app x) ≫ over.hom.app x = 𝟙 x.base :=
    HodgeAtoms.strongTransOfFibredFunctorIso_base
      (fun U => (inferInstance : IsGroupoid (Ecal.toSchPseudofunctor.obj ⟨U⟩))) Ψ over
  let tau : Pseudofunctor.CoGrothendieck.map w0 ⋙ model.functor ≅ Psi0.functor :=
    Functor.isoWhiskerRight e0 model.functor ≪≫
      Functor.isoWhiskerLeft Psi0.functor model.counitIso
  let etaTotal : Pseudofunctor.CoGrothendieck.map (w0 ≫ p) ≅
      Pseudofunctor.CoGrothendieck.map (pW ≫ g) :=
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq w0 p) ≪≫
      Functor.isoWhiskerRight e0 (Pseudofunctor.CoGrothendieck.map p) ≪≫ ζ
  have hMid_app : ∀ x : W.toSchPseudofunctor.CoGrothendieck,
      hMid.hom.app x =
        hModel.inv.app (Ψ.obj x) ≫
          π.map (model.counitIso.hom.app (Psi0.functor.obj x)) := by
    intro x
    simp [hMid, hModelInv, hCounitπ]
    exact Category.id_comp _
  have hζBas_app : ∀ x : W.toSchPseudofunctor.CoGrothendieck,
      hModel.hom.app (Ψ.obj x) ≫ ζBas.hom.app x =
        π.map (model.counitIso.hom.app (Psi0.functor.obj x)) ≫ hPsi.hom.app x := by
    intro x
    have hcomp : ζBas.hom.app x = hMid.hom.app x ≫ hPsi.hom.app x := by
      simp [ζBas]
    calc
      hModel.hom.app (Ψ.obj x) ≫ ζBas.hom.app x
          = hModel.hom.app (Ψ.obj x) ≫ (hMid.hom.app x ≫ hPsi.hom.app x) := by rw [hcomp]
      _ = hModel.hom.app (Ψ.obj x) ≫
            ((hModel.inv.app (Ψ.obj x) ≫
              π.map (model.counitIso.hom.app (Psi0.functor.obj x))) ≫ hPsi.hom.app x) := by
              rw [hMid_app x]
      _ = (hModel.hom.app (Ψ.obj x) ≫ hModel.inv.app (Ψ.obj x)) ≫
            (π.map (model.counitIso.hom.app (Psi0.functor.obj x)) ≫ hPsi.hom.app x) := by
              simp only [Category.assoc]
      _ = π.map (model.counitIso.hom.app (Psi0.functor.obj x)) ≫ hPsi.hom.app x := by
              rw [hModel.hom_inv_id_app (Ψ.obj x), Category.id_comp]
  have htau_app : ∀ x : W.toSchPseudofunctor.CoGrothendieck,
      tau.hom.app x =
        model.functor.map (e0.hom.app x) ≫
          model.counitIso.hom.app (Psi0.functor.obj x) := by
    intro x
    simp [tau]
  have heta_app : ∀ x : W.toSchPseudofunctor.CoGrothendieck,
      etaTotal.hom.app x =
        (Pseudofunctor.CoGrothendieck.map p).map (e0.hom.app x) ≫
          ζ.hom.app x := by
    intro x
    simp [etaTotal]
  have heta_base : ∀ x, (etaTotal.hom.app x).base = 𝟙 x.base := by
    intro x
    have hE0Base : (e0.hom.app x).base = over.inv.app x := by
      have h' : (e0.hom.app x).base ≫ over.hom.app x = 𝟙 x.base := he0_base x
      apply (cancel_mono (over.hom.app x)).1
      rw [h']
      exact (over.inv_hom_id_app x).symm
    have hbase_comp :
        ((Pseudofunctor.CoGrothendieck.map p).map (e0.hom.app x) ≫
          ζ.hom.app x).base = 𝟙 x.base := by
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
      have hmapbase :
          ((Pseudofunctor.CoGrothendieck.map p).map (e0.hom.app x)).base =
            (e0.hom.app x).base := rfl
      have hζbase : (ζ.hom.app x).base = over.hom.app x := rfl
      rw [hmapbase, hζbase, hE0Base, over.inv_hom_id_app x]
      rfl
    rw [heta_app x]
    exact hbase_comp
  obtain ⟨cell, hcell⟩ := HodgeAtoms.Stack.exists_strongTransIso_of_total
    (α := w0 ≫ p) (β := pW ≫ g) etaTotal heta_base
  have hmapw0 : (Pseudofunctor.CoGrothendieck.map w0).IsEquivalence := by
    apply Functor.isEquivalence_of_iso e0.symm
  have fibre_equiv : ∀ T : Scheme.{0},
      (w0.app ⟨op T⟩).toFunctor.IsEquivalence := by
    intro T
    let pF := Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor
    let pG := Pseudofunctor.CoGrothendieck.forget Ecal.toSchPseudofunctor
    have toStacksF : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids pF := by
      refine ⟨?_, ?_⟩
      · intro V U f x hx
        subst hx
        obtain ⟨y, φ, hφ⟩ := (inferInstance : pF.IsPreFibered).exists_isCartesian' (a := x) f
        exact ⟨y, φ, inferInstance⟩
      · intro x y z φ ψ f hf
        have hcart : pF.IsStronglyCartesian (pF.map φ) φ :=
          CategoryTheory.Functor.IsFiberedInGroupoids.isStronglyCartesian (p := pF) (pF.map φ) φ
        have hfr : pF.IsHomLift (f ≫ pF.map φ) ψ := by
          rw [hf]; infer_instance
        obtain ⟨χ, hχ, huniq⟩ := hcart.universal_property' f ψ
        have hχlift : pF.IsHomLift f χ := hχ.1
        have hχmap : pF.map χ = f := (CategoryTheory.IsHomLift.eq_of_isHomLift pF f χ).symm
        refine ⟨χ, ⟨hχmap, hχ.2⟩, ?_⟩
        intro χ' hχ'
        apply huniq χ'
        refine ⟨?_, hχ'.2⟩
        rw [← hχ'.1]
        infer_instance
    have toStacksG : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids pG := by
      refine ⟨?_, ?_⟩
      · intro V U f x hx
        subst hx
        obtain ⟨y, φ, hφ⟩ := (inferInstance : pG.IsPreFibered).exists_isCartesian' (a := x) f
        exact ⟨y, φ, inferInstance⟩
      · intro x y z φ ψ f hf
        have hcart : pG.IsStronglyCartesian (pG.map φ) φ :=
          CategoryTheory.Functor.IsFiberedInGroupoids.isStronglyCartesian (p := pG) (pG.map φ) φ
        have hfr : pG.IsHomLift (f ≫ pG.map φ) ψ := by
          rw [hf]; infer_instance
        obtain ⟨χ, hχ, huniq⟩ := hcart.universal_property' f ψ
        have hχlift : pG.IsHomLift f χ := hχ.1
        have hχmap : pG.map χ = f := (CategoryTheory.IsHomLift.eq_of_isHomLift pG f χ).symm
        refine ⟨χ, ⟨hχmap, hχ.2⟩, ?_⟩
        intro χ' hχ'
        apply huniq χ'
        refine ⟨?_, hχ'.2⟩
        rw [← hχ'.1]
        infer_instance
    have hfib := (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.isEquivalence_iff_forall_fiber
      pF pG toStacksF toStacksG
      (Pseudofunctor.CoGrothendieck.map w0)
      (Pseudofunctor.CoGrothendieck.map_comp_forget w0)).mp hmapw0 T
    let eW : W.toSchPseudofunctor.obj ⟨op T⟩ ⥤
        CategoryTheory.Functor.Fiber pF T :=
      CategoryTheory.Functor.Fiber.inducedFunctor
        (Pseudofunctor.CoGrothendieck.comp_const W.toSchPseudofunctor T)
    let eE : Ecal.toSchPseudofunctor.obj ⟨op T⟩ ⥤
        CategoryTheory.Functor.Fiber pG T :=
      CategoryTheory.Functor.Fiber.inducedFunctor
        (Pseudofunctor.CoGrothendieck.comp_const Ecal.toSchPseudofunctor T)
    let mapp := Stacks.CategoryTheory.Functor.Fiber.mapOfComp pF pG
      (Pseudofunctor.CoGrothendieck.map w0)
      (Pseudofunctor.CoGrothendieck.map_comp_forget w0) T
    have hmapp : mapp.IsEquivalence := hfib
    have hcomp_eq : (w0.app ⟨op T⟩).toFunctor ⋙ eE = eW ⋙ mapp := by
      have hobj : ∀ x, ((w0.app ⟨op T⟩).toFunctor ⋙ eE).obj x = (eW ⋙ mapp).obj x :=
        fun x => Subtype.ext rfl
      refine CategoryTheory.Functor.ext hobj (fun x y φ => ?_)
      apply CategoryTheory.Functor.Fiber.hom_ext
      have mapEqToHom : ∀ {A B : CategoryTheory.Functor.Fiber pG T} (h : A = B),
          CategoryTheory.Functor.Fiber.fiberInclusion.map (eqToHom h) =
            eqToHom (congrArg CategoryTheory.Functor.Fiber.fiberInclusion.obj h) := by
        intro A B h
        cases h
        rfl
      have hobj_val : ∀ x, congrArg CategoryTheory.Functor.Fiber.fiberInclusion.obj (hobj x) = rfl := by
        intro x
        rfl
      simp only [Functor.comp_map]
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        mapEqToHom (hobj x), mapEqToHom (hobj y).symm, hobj_val x, hobj_val y]
      simp only [CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id]
      change (Pseudofunctor.CoGrothendieck.ι Ecal.toSchPseudofunctor T).map
        ((w0.app ⟨op T⟩).toFunctor.map φ) =
        (Pseudofunctor.CoGrothendieck.map w0).map
          ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor T).map φ)
      exact (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι w0 T φ).symm
    have hcomp_equiv : ((w0.app ⟨op T⟩).toFunctor ⋙ eE).IsEquivalence := by
      rw [hcomp_eq]
      infer_instance
    exact Functor.isEquivalence_of_comp_right (w0.app ⟨op T⟩).toFunctor eE
  letI : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (w0.app a).toFunctor.IsEquivalence := by
    intro a
    have ha : a = ⟨op a.as.unop⟩ := by
      cases a with
      | mk U =>
        cases U with
        | op T => rfl
    rw [ha]
    exact fibre_equiv a.as.unop
  let w : Bicategory.Equivalence W.toSchPseudofunctor Ecal.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence w0
  have hcell_y : ∀ x : W.toSchPseudofunctor.CoGrothendieck,
      (HodgeAtoms.Stack.totalModificationComponent cell x).hom = etaTotal.hom.app x := by
    intro x
    rw [HodgeAtoms.Stack.totalModificationComponent_hom]
    exact hcell x.base x.fiber
  have heq : ∀ y : W.toSchPseudofunctor.CoGrothendieck,
      π.map (tau.hom.app y) ≫ hPsi.hom.app y =
        hModel.hom.app ((Pseudofunctor.CoGrothendieck.map w0).obj y) ≫
          bc.map (totalModificationComponent cell y).hom := by
    intro y
    calc
      π.map (tau.hom.app y) ≫ hPsi.hom.app y
          = π.map (model.functor.map (e0.hom.app y)) ≫
              (π.map (model.counitIso.hom.app (Psi0.functor.obj y)) ≫ hPsi.hom.app y) := by
                rw [htau_app y, Functor.map_comp, Category.assoc]
      _ = π.map (model.functor.map (e0.hom.app y)) ≫
              (hModel.hom.app (Ψ.obj y) ≫ bc.map (ζ.hom.app y)) := by
                rw [← hζBas_app y, hζ_map y]
      _ = (π.map (model.functor.map (e0.hom.app y)) ≫ hModel.hom.app (Ψ.obj y)) ≫
              bc.map (ζ.hom.app y) := by rw [Category.assoc]
      _ = (hModel.hom.app ((Pseudofunctor.CoGrothendieck.map w0).obj y) ≫
              bc.map ((Pseudofunctor.CoGrothendieck.map p).map (e0.hom.app y))) ≫
              bc.map (ζ.hom.app y) := by
                have hnat := hModel.hom.naturality (e0.hom.app y)
                simp only [Functor.comp_map] at hnat
                exact congrArg (fun m => m ≫ bc.map (ζ.hom.app y)) hnat
      _ = hModel.hom.app ((Pseudofunctor.CoGrothendieck.map w0).obj y) ≫
              bc.map ((Pseudofunctor.CoGrothendieck.map p).map (e0.hom.app y) ≫
                ζ.hom.app y) := by
                rw [Functor.map_comp, Category.assoc]
      _ = hModel.hom.app ((Pseudofunctor.CoGrothendieck.map w0).obj y) ≫
              bc.map (totalModificationComponent cell y).hom := by
                rw [hcell_y y, heta_app y]
  refine ⟨w, tau, cell, ?_⟩
  change ∀ y : W.toSchPseudofunctor.CoGrothendieck,
      π.map (tau.hom.app y) ≫ hPsi.hom.app y =
        hModel.hom.app ((Pseudofunctor.CoGrothendieck.map w0).obj y) ≫
          bc.map (totalModificationComponent cell y).hom
  exact heq

end HodgeAtoms.Stack
