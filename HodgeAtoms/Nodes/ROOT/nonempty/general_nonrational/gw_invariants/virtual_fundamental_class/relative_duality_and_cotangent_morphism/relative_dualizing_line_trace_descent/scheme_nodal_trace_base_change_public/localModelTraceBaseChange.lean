module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.localModelTrace
public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingComplexTensorDescription
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.TorIndependentBaseChange
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.DerivedStructureSheaf
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedPullback
public import StacksFrontier.CategoryTheory.Adjunction.BaseChangeSquare
import StacksFrontier.AlgebraicGeometry.BlowupTwistUnit.TopFormsTrace

public section

open CategoryTheory AlgebraicGeometry
open Stacks.Duality

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace HodgeAtoms
namespace LocalModel

noncomputable section

/-- In the locally small model, a trace with the duality bijectivity property on an object of
the quasi-coherent derived category base changes to a trace on its derived pullback. The
base-changed trace satisfies the derived base-change square and the same bijectivity property. -/
theorem trace_baseChange_bijective
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y)
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    [CompactSpace X'] [QuasiSeparatedSpace X']
    [CompactSpace Y'] [QuasiSeparatedSpace Y']
    (M : Stacks.Duality.quasiCoherentDerivedCategory X)
    (τ : (Stacks.Duality.derivedPushforward f).obj M.obj ⟶
      (Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y).obj)
    (hτ : ∀ K : DerivedCategory X.Modules,
      (∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ M.obj =>
        (Stacks.Duality.derivedPushforward f).map t ≫ τ)) :
    ∃ τ' : (Stacks.Duality.derivedPushforward f').obj
        ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M).obj ⟶
      (Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y').obj,
      (let hpushg' := Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs g'
       let hpushf := Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f
       let hpushf' := Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f'
       let hpushg := Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs g
       let hpullg := Stacks.Duality.isQuasicoherent_homology_derivedPullback' g
       let hpullg' := Stacks.Duality.isQuasicoherent_homology_derivedPullback' g'
       (Stacks.Duality.quasiCoherentDerivedBaseChange g' f' f g
          hpushg' hpushf hpushf' hpushg hpullg hpullg' sq.w).app M |>.hom ≫ τ' =
        (Stacks.Duality.derivedPullback g).map τ ≫
          ((Stacks.Duality.DerivedPushforward.quasiCoherentDerivedPullbackDerivedStructureSheafIsoOfIsQuasicoherent
            g hpullg).hom).hom) ∧
      (∀ K : DerivedCategory X'.Modules,
        (∀ j : ℤ, ((DerivedCategory.homologyFunctor X'.Modules j).obj K).IsQuasicoherent) →
        Function.Bijective (fun t : K ⟶
            (Stacks.Duality.quasiCoherentDerivedPullback' g').obj M |>.obj =>
          (Stacks.Duality.derivedPushforward f').map t ≫ τ')) := by
  let hpushf : ∀ (K : Stacks.Duality.quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((Stacks.Duality.derivedPushforward f).obj K.obj)).IsQuasicoherent :=
    Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f
  let hpushf' : ∀ (K : Stacks.Duality.quasiCoherentDerivedCategory X') (i : ℤ),
      ((DerivedCategory.homologyFunctor Y'.Modules i).obj
        ((Stacks.Duality.derivedPushforward f').obj K.obj)).IsQuasicoherent :=
    Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f'
  let hpushg' : ∀ (K : Stacks.Duality.quasiCoherentDerivedCategory X') (i : ℤ),
      ((DerivedCategory.homologyFunctor X.Modules i).obj
        ((Stacks.Duality.derivedPushforward g').obj K.obj)).IsQuasicoherent :=
    Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs g'
  let hpushg : ∀ (K : Stacks.Duality.quasiCoherentDerivedCategory Y') (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((Stacks.Duality.derivedPushforward g).obj K.obj)).IsQuasicoherent :=
    Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs g
  let hpullg : ∀ (K : Stacks.Duality.quasiCoherentDerivedCategory Y) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y'.Modules i).obj
        ((Stacks.Duality.derivedPullback g).obj K.obj)).IsQuasicoherent :=
    Stacks.Duality.isQuasicoherent_homology_derivedPullback' g
  let hpullg' : ∀ (K : Stacks.Duality.quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor X'.Modules i).obj
        ((Stacks.Duality.derivedPullback g').obj K.obj)).IsQuasicoherent :=
    Stacks.Duality.isQuasicoherent_homology_derivedPullback' g'
  let ωYqc : Stacks.Duality.quasiCoherentDerivedCategory Y :=
    Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y
  let ωY'qc : Stacks.Duality.quasiCoherentDerivedCategory Y' :=
    Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y'
  let ωXqc : Stacks.Duality.quasiCoherentDerivedCategory X :=
    Stacks.Duality.relativeDualizingComplex f hpushf ωYqc
  let ωX'qc : Stacks.Duality.quasiCoherentDerivedCategory X' :=
    Stacks.Duality.relativeDualizingComplex f' hpushf' ωY'qc
  let τf : (Stacks.Duality.quasiCoherentDerivedPushforward f hpushf).obj ωXqc ⟶ ωYqc :=
    Stacks.Duality.relativeDualizingComplexTrace f hpushf ωYqc
  let τf' : (Stacks.Duality.quasiCoherentDerivedPushforward f' hpushf').obj ωX'qc ⟶ ωY'qc :=
    Stacks.Duality.relativeDualizingComplexTrace f' hpushf' ωY'qc
  -- A bijective trace exhibits `M` as the relative dualizing complex.
  have hτfM : Function.Bijective
      (fun t : M.obj ⟶ ωXqc.obj =>
        (Stacks.Duality.derivedPushforward f).map t ≫ τf.hom) :=
    relativeDualizingTrace_bijective f hpushf ωYqc M.obj M.property
  have hτfX : Function.Bijective
      (fun t : ωXqc.obj ⟶ ωXqc.obj =>
        (Stacks.Duality.derivedPushforward f).map t ≫ τf.hom) :=
    relativeDualizingTrace_bijective f hpushf ωYqc ωXqc.obj ωXqc.property
  obtain ⟨s, hs⟩ := hτfM.2 τ
  obtain ⟨t, ht⟩ := (hτ ωXqc.obj ωXqc.property).2 τf.hom
  have hs' : (Stacks.Duality.derivedPushforward f).map s ≫ τf.hom = τ := hs
  have ht' : (Stacks.Duality.derivedPushforward f).map t ≫ τ = τf.hom := ht
  have hst : s ≫ t = 𝟙 M.obj := by
    apply (hτ M.obj M.property).1
    calc
      (Stacks.Duality.derivedPushforward f).map (s ≫ t) ≫ τ
          = (Stacks.Duality.derivedPushforward f).map s ≫
              ((Stacks.Duality.derivedPushforward f).map t ≫ τ) := by
              rw [Functor.map_comp, Category.assoc]
      _ = (Stacks.Duality.derivedPushforward f).map s ≫ τf.hom := by rw [ht']
      _ = τ := hs'
      _ = (Stacks.Duality.derivedPushforward f).map (𝟙 M.obj) ≫ τ := by
            rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hts : t ≫ s = 𝟙 ωXqc.obj := by
    apply hτfX.1
    calc
      (Stacks.Duality.derivedPushforward f).map (t ≫ s) ≫ τf.hom
          = (Stacks.Duality.derivedPushforward f).map t ≫
              ((Stacks.Duality.derivedPushforward f).map s ≫ τf.hom) := by
              rw [Functor.map_comp, Category.assoc]
      _ = (Stacks.Duality.derivedPushforward f).map t ≫ τ := by rw [hs']
      _ = τf.hom := ht'
      _ = (Stacks.Duality.derivedPushforward f).map (𝟙 ωXqc.obj) ≫ τf.hom := by
            rw [CategoryTheory.Functor.map_id, Category.id_comp]
  let eQCIso : M ≅ ωXqc :=
    { hom := ObjectProperty.homMk s
      inv := ObjectProperty.homMk t
      hom_inv_id := ObjectProperty.hom_ext _ (by simpa using hst)
      inv_hom_id := ObjectProperty.hom_ext _ (by simpa using hts) }
  let relbc : (Stacks.Duality.quasiCoherentDerivedPullback' g').obj ωXqc ≅ ωX'qc :=
    Stacks.Duality.relativeDualizingBaseChangeIso f sq
  let e' : (Stacks.Duality.quasiCoherentDerivedPullback' g').obj M ≅ ωX'qc :=
    (Stacks.Duality.quasiCoherentDerivedPullback' g').mapIso eQCIso ≪≫ relbc
  let e'D : ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M).obj ≅ ωX'qc.obj :=
    { hom := e'.hom.hom
      inv := e'.inv.hom
      hom_inv_id := by simp
      inv_hom_id := by simp }
  let τ' : (Stacks.Duality.derivedPushforward f').obj
      ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M).obj ⟶
      (Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y').obj :=
    (Stacks.Duality.derivedPushforward f').map e'D.hom ≫ τf'.hom
  let bc := Stacks.Duality.quasiCoherentDerivedBaseChange g' f' f g
    hpushg' hpushf hpushf' hpushg hpullg hpullg' sq.w
  let structureIso :=
    Stacks.Duality.DerivedPushforward.quasiCoherentDerivedPullbackDerivedStructureSheafIsoOfIsQuasicoherent
      g hpullg
  -- The base-change comparison of the identity line, read on underlying morphisms.
  have he'D : e'D.hom =
      (Stacks.Duality.derivedPullback g').map s ≫ relbc.hom.hom := by
    dsimp [e'D, e', eQCIso]
  have hnat :
      (bc.app M).hom ≫
          (Stacks.Duality.derivedPushforward f').map
            ((Stacks.Duality.derivedPullback g').map s) =
        (Stacks.Duality.derivedPullback g).map
            ((Stacks.Duality.derivedPushforward f).map s) ≫ (bc.app ωXqc).hom := by
    have hraw := congrArg (fun u => u.hom) (bc.naturality eQCIso.hom).symm
    dsimp [eQCIso] at hraw
    simpa only [ObjectProperty.FullSubcategory.comp_hom,
      Stacks.Duality.quasiCoherentDerivedPullback_map_hom,
      Stacks.BlowupTwistUnit.quasiCoherentDerivedPushforward_map_hom,
      ObjectProperty.homMk_hom] using hraw
  have hstacks :
      (Stacks.Duality.derivedPullback g).map τf.hom ≫ structureIso.hom.hom =
        (bc.app ωXqc).hom ≫
          (Stacks.Duality.derivedPushforward f').map relbc.hom.hom ≫ τf'.hom := by
    have h := congrArg (fun u => u.hom)
      (Stacks.Duality.map_trace_comp_eq_baseChange_comp_trace f sq).2
    dsimp only [relativeDualizingComplex, relativeDualizingComplexTrace,
      hpushf, hpushf', hpushg', hpushg, hpullg, hpullg',
      ωXqc, ωX'qc, ωYqc, ωY'qc, τf, τf', bc, structureIso, relbc] at h ⊢
    exact h
  refine ⟨τ', ?_, ?_⟩
  · calc
      (bc.app M).hom ≫ τ'
          = (bc.app M).hom ≫
              (Stacks.Duality.derivedPushforward f').map e'D.hom ≫ τf'.hom := rfl
      _ = (bc.app M).hom ≫
              (Stacks.Duality.derivedPushforward f').map
                ((Stacks.Duality.derivedPullback g').map s ≫ relbc.hom.hom) ≫ τf'.hom := by
            rw [he'D]
      _ = (bc.app M).hom ≫
              (Stacks.Duality.derivedPushforward f').map
                ((Stacks.Duality.derivedPullback g').map s) ≫
              (Stacks.Duality.derivedPushforward f').map relbc.hom.hom ≫ τf'.hom := by
            simp only [Functor.map_comp, Category.assoc]
      _ = ((bc.app M).hom ≫
              (Stacks.Duality.derivedPushforward f').map
                ((Stacks.Duality.derivedPullback g').map s)) ≫
              (Stacks.Duality.derivedPushforward f').map relbc.hom.hom ≫ τf'.hom := by
            simp only [Category.assoc]
      _ = ((Stacks.Duality.derivedPullback g).map
                ((Stacks.Duality.derivedPushforward f).map s) ≫
              (bc.app ωXqc).hom) ≫
              (Stacks.Duality.derivedPushforward f').map relbc.hom.hom ≫ τf'.hom := by
            rw [hnat]
      _ = (Stacks.Duality.derivedPullback g).map
                ((Stacks.Duality.derivedPushforward f).map s) ≫
              ((bc.app ωXqc).hom ≫
                (Stacks.Duality.derivedPushforward f').map relbc.hom.hom ≫ τf'.hom) := by
            simp only [Category.assoc]
      _ = (Stacks.Duality.derivedPullback g).map
                ((Stacks.Duality.derivedPushforward f).map s) ≫
              ((Stacks.Duality.derivedPullback g).map τf.hom ≫ structureIso.hom.hom) := by
            rw [← hstacks]
      _ = (Stacks.Duality.derivedPullback g).map
                ((Stacks.Duality.derivedPushforward f).map s ≫ τf.hom) ≫
              structureIso.hom.hom := by
            simp only [Functor.map_comp, Category.assoc]
      _ = (Stacks.Duality.derivedPullback g).map τ ≫ structureIso.hom.hom := by rw [hs']
  · intro K hK
    let hτf'K : Function.Bijective
        (fun t : K ⟶ ωX'qc.obj =>
          (Stacks.Duality.derivedPushforward f').map t ≫ τf'.hom) :=
      relativeDualizingTrace_bijective f' hpushf'
        (Stacks.Duality.DerivedPushforward.derivedStructureSheaf Y') K hK
    have hpost : Function.Bijective
        (fun t : K ⟶ ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M).obj =>
          t ≫ e'D.hom) := by
      constructor
      · intro a b hab
        have h := congrArg (fun z => z ≫ e'D.inv) hab
        simpa only [Category.assoc, e'D.hom_inv_id, Category.comp_id] using h
      · intro a
        exact ⟨a ≫ e'D.inv, by
          simp only [Category.assoc, e'D.inv_hom_id, Category.comp_id]⟩
    have hcomp := hτf'K.comp hpost
    have hfun : (fun t : K ⟶
          ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M).obj =>
        (Stacks.Duality.derivedPushforward f').map t ≫ τ') =
        (fun u : K ⟶ ωX'qc.obj =>
          (Stacks.Duality.derivedPushforward f').map u ≫ τf'.hom) ∘
        (fun t : K ⟶
          ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M).obj =>
          t ≫ e'D.hom) := by
      funext t
      simp only [Function.comp_apply]
      change (Stacks.Duality.derivedPushforward f').map t ≫
          ((Stacks.Duality.derivedPushforward f').map e'D.hom ≫ τf'.hom) =
        (Stacks.Duality.derivedPushforward f').map (t ≫ e'D.hom) ≫ τf'.hom
      rw [Functor.map_comp, Category.assoc]
    rw [hfun]
    exact hcomp

end

end LocalModel
end HodgeAtoms

end
