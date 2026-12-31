module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

@[expose] public section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj
namespace HodgeAtoms
set_option quotPrecheck false

local notation "Pline[" B "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" S "," X "," I "]" => Bl[X ⊗ Pline[S], C[X,I]]
local notation "E[" X "," I "]" => C[X,I].exceptionalDivisor


private theorem hyperplaneIdealLawsAux : ∀ {W0 A1 A2 : Scheme} {E : W0.Modules}
    {ii : E ⟶ 𝟙_ W0.Modules} {a q : A1 ⟶ W0} {m b r : A2 ⟶ A1} {u : W0 ⟶ A1}
    (hua : u ≫ a = 𝟙 W0) (huq : u ≫ q = 𝟙 W0)
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (φ : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E)
    (hcompat : φ.hom ≫ (Scheme.Modules.pullback q).map ii ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom =
      (Scheme.Modules.pullback a).map ii ≫ (Scheme.Modules.pullbackObjUnitIso a).hom)
    [Mono ii] [Mono ((Scheme.Modules.pullback (r ≫ q)).map ii ≫
        (Scheme.Modules.pullbackObjUnitIso (r ≫ q)).hom)],
    ((Scheme.Modules.pullbackId W0).inv.app E ≫
      (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
      (Scheme.Modules.pullbackComp u a).inv.app E ≫
      (Scheme.Modules.pullback u).map φ.hom ≫
      (Scheme.Modules.pullbackComp u q).hom.app E ≫
      (Scheme.Modules.pullbackCongr huq).hom.app E ≫
      (Scheme.Modules.pullbackId W0).hom.app E = 𝟙 E) ∧
    ((Scheme.Modules.pullbackComp m a).inv.app E ≫
      (Scheme.Modules.pullback m).map φ.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app E ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app E =
    (Scheme.Modules.pullbackCongr hma).hom.app E ≫
      (Scheme.Modules.pullbackComp b a).inv.app E ≫
      (Scheme.Modules.pullback b).map φ.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app E ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app E ≫
      (Scheme.Modules.pullbackComp r a).inv.app E ≫
      (Scheme.Modules.pullback r).map φ.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app E) := by
    intro W0 A1 A2 E ii a q m b r u hua huq hma hbq hmq φ hcompat hmonoI hmonoRQ
    haveI := hmonoI
    haveI := hmonoRQ
    have hcomp : ∀ {W0 U V : Scheme} {E : W0.Modules} {ii : E ⟶ 𝟙_ W0.Modules} (g : V ⟶ U) (f : U ⟶ W0),
        (Scheme.Modules.pullbackComp g f).inv.app E ≫
          (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map ii ≫
            (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
          (Scheme.Modules.pullbackObjUnitIso g).hom =
        (Scheme.Modules.pullback (g ≫ f)).map ii ≫ (Scheme.Modules.pullbackObjUnitIso (g ≫ f)).hom := by
      intro W0 U V E ii g f
      have hnat := (Scheme.Modules.pullbackComp g f).inv.naturality ii
      simp only [CategoryTheory.Functor.comp_map] at hnat
      simp only [CategoryTheory.Functor.map_comp, Category.assoc,
        ← Scheme.Modules.pullbackObjUnitIso_comp g f]
      rw [reassoc_of% hnat]
    have hcompHom : ∀ {W0 U V : Scheme} {E : W0.Modules} {ii : E ⟶ 𝟙_ W0.Modules} (g : V ⟶ U) (f : U ⟶ W0),
        (Scheme.Modules.pullbackComp g f).hom.app E ≫
          ((Scheme.Modules.pullback (g ≫ f)).map ii ≫
            (Scheme.Modules.pullbackObjUnitIso (g ≫ f)).hom) =
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map ii ≫
            (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
          (Scheme.Modules.pullbackObjUnitIso g).hom := by
      intro W0 U V E ii g f
      rw [← cancel_epi ((Scheme.Modules.pullbackComp g f).inv.app E)]
      simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      simp only [Category.assoc]
      exact (hcomp g f).symm
    have hcongr : ∀ {W0 Y : Scheme} {E : W0.Modules} {ii : E ⟶ 𝟙_ W0.Modules} {f₁ f₂ : Y ⟶ W0} (h : f₁ = f₂),
        (Scheme.Modules.pullbackCongr h).hom.app E ≫
          ((Scheme.Modules.pullback f₂).map ii ≫ (Scheme.Modules.pullbackObjUnitIso f₂).hom) =
        (Scheme.Modules.pullback f₁).map ii ≫ (Scheme.Modules.pullbackObjUnitIso f₁).hom := by
      intro W0 Y E ii f₁ f₂ h
      cases h
      simp [Scheme.Modules.pullbackCongr]
    have hidHom : (Scheme.Modules.pullbackId W0).hom.app E ≫ ii =
        (Scheme.Modules.pullback (𝟙 W0)).map ii ≫
          (Scheme.Modules.pullbackObjUnitIso (𝟙 W0)).hom := by
      rw [Scheme.Modules.pullbackObjUnitIso_id]
      have hnat := (Scheme.Modules.pullbackId W0).hom.naturality ii
      simpa using hnat
    have hidInv : (Scheme.Modules.pullbackId W0).inv.app E ≫
          ((Scheme.Modules.pullback (𝟙 W0)).map ii ≫
            (Scheme.Modules.pullbackObjUnitIso (𝟙 W0)).hom) = ii := by
      rw [Scheme.Modules.pullbackObjUnitIso_id]
      have hnat := (Scheme.Modules.pullbackId W0).inv.naturality ii
      simp only [CategoryTheory.Functor.id_map] at hnat
      rw [← reassoc_of% hnat, Iso.inv_hom_id_app]
      exact Category.comp_id ii
    constructor
    · rw [← cancel_mono ii]
      calc ((Scheme.Modules.pullbackId W0).inv.app E ≫
            (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
            (Scheme.Modules.pullbackComp u a).inv.app E ≫
            (Scheme.Modules.pullback u).map φ.hom ≫
            (Scheme.Modules.pullbackComp u q).hom.app E ≫
            (Scheme.Modules.pullbackCongr huq).hom.app E ≫
            (Scheme.Modules.pullbackId W0).hom.app E) ≫ ii
          = (Scheme.Modules.pullbackId W0).inv.app E ≫
            (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
            (Scheme.Modules.pullbackComp u a).inv.app E ≫
            (Scheme.Modules.pullback u).map φ.hom ≫
            (Scheme.Modules.pullbackComp u q).hom.app E ≫
            (Scheme.Modules.pullbackCongr huq).hom.app E ≫
            ((Scheme.Modules.pullback (𝟙 W0)).map ii ≫
              (Scheme.Modules.pullbackObjUnitIso (𝟙 W0)).hom) := by
            simp only [Category.assoc]
            rw [hidHom]
        _ = (Scheme.Modules.pullbackId W0).inv.app E ≫
            (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
            (Scheme.Modules.pullbackComp u a).inv.app E ≫
            (Scheme.Modules.pullback u).map φ.hom ≫
            (Scheme.Modules.pullbackComp u q).hom.app E ≫
            ((Scheme.Modules.pullback (u ≫ q)).map ii ≫
              (Scheme.Modules.pullbackObjUnitIso (u ≫ q)).hom) := by
            rw [hcongr huq]
        _ = (Scheme.Modules.pullbackId W0).inv.app E ≫
            (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
            (Scheme.Modules.pullbackComp u a).inv.app E ≫
            (Scheme.Modules.pullback u).map φ.hom ≫
            (Scheme.Modules.pullback u).map ((Scheme.Modules.pullback q).map ii ≫
              (Scheme.Modules.pullbackObjUnitIso q).hom) ≫
            (Scheme.Modules.pullbackObjUnitIso u).hom := by
            rw [hcompHom u q]
        _ = (Scheme.Modules.pullbackId W0).inv.app E ≫
            (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
            (Scheme.Modules.pullbackComp u a).inv.app E ≫
            (Scheme.Modules.pullback u).map (φ.hom ≫
              ((Scheme.Modules.pullback q).map ii ≫
                (Scheme.Modules.pullbackObjUnitIso q).hom)) ≫
            (Scheme.Modules.pullbackObjUnitIso u).hom := by
            rw [← reassoc_of% CategoryTheory.Functor.map_comp (Scheme.Modules.pullback u)
              φ.hom ((Scheme.Modules.pullback q).map ii ≫
                (Scheme.Modules.pullbackObjUnitIso q).hom)]
        _ = (Scheme.Modules.pullbackId W0).inv.app E ≫
            (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
            (Scheme.Modules.pullbackComp u a).inv.app E ≫
            (Scheme.Modules.pullback u).map ((Scheme.Modules.pullback a).map ii ≫
              (Scheme.Modules.pullbackObjUnitIso a).hom) ≫
            (Scheme.Modules.pullbackObjUnitIso u).hom := by
            rw [hcompat]
        _ = (Scheme.Modules.pullbackId W0).inv.app E ≫
            (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
            ((Scheme.Modules.pullback (u ≫ a)).map ii ≫
              (Scheme.Modules.pullbackObjUnitIso (u ≫ a)).hom) := by
            rw [hcomp u a]
        _ = (Scheme.Modules.pullbackId W0).inv.app E ≫
            ((Scheme.Modules.pullback (𝟙 W0)).map ii ≫
              (Scheme.Modules.pullbackObjUnitIso (𝟙 W0)).hom) := by
            rw [hcongr hua.symm]
        _ = ii := hidInv
        _ = 𝟙 E ≫ ii := (Category.id_comp ii).symm

    · rw [← cancel_mono ((Scheme.Modules.pullback (r ≫ q)).map ii ≫
        (Scheme.Modules.pullbackObjUnitIso (r ≫ q)).hom)]
      simp only [Category.assoc]
      rw [hcongr hmq, hcompHom m q,
        ← reassoc_of% CategoryTheory.Functor.map_comp (Scheme.Modules.pullback m)
          φ.hom ((Scheme.Modules.pullback q).map ii ≫
            (Scheme.Modules.pullbackObjUnitIso q).hom), hcompat, hcomp m a,
        hcompHom r q,
        ← reassoc_of% CategoryTheory.Functor.map_comp (Scheme.Modules.pullback r)
          φ.hom ((Scheme.Modules.pullback q).map ii ≫
            (Scheme.Modules.pullbackObjUnitIso q).hom), hcompat, hcomp r a,
        hcongr hbq, hcompHom b q,
        ← reassoc_of% CategoryTheory.Functor.map_comp (Scheme.Modules.pullback b)
          φ.hom ((Scheme.Modules.pullback q).map ii ≫
            (Scheme.Modules.pullbackObjUnitIso q).hom), hcompat, hcomp b a,
        hcongr hma]


private theorem hyperplaneIdealLinearizationData : ∀ {S : Scheme} (X : Over S)
    (Z : X.left.IdealSheafData)
    (model : (Σ T : Grp (Over S), ModObj T.X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))))
    [IsLocallyNoetherian (W[S,X,Z]).left]
    (g : degenerationGeometry X Z model)
    [ModObj model.1.X (Over.mk (W[S,X,Z]).hom)],
    Flat model.1.X.hom →
    (masterBlowupCentre X Z).exceptionalDivisor.comap
        ((Over.forget S).map (ModObj.smul (M := model.1.X) (X := Over.mk (W[S,X,Z]).hom))) =
      (masterBlowupCentre X Z).exceptionalDivisor.comap
        ((Over.forget S).map (snd model.1.X (Over.mk (W[S,X,Z]).hom))) →
    Flat ((Over.forget S).map (ModObj.smul (M := model.1.X) (X := Over.mk (W[S,X,Z]).hom))) →
    Flat ((Over.forget S).map (snd model.1.X (Over.mk (W[S,X,Z]).hom))) →
    ∃ linIso : (Scheme.Modules.pullback
          ((Over.forget S).map (ModObj.smul (M := model.1.X) (X := Over.mk (W[S,X,Z]).hom)))).obj
          g.deformationCartier.toInvertibleSheaf.obj ≅
        (Scheme.Modules.pullback
          ((Over.forget S).map (snd model.1.X (Over.mk (W[S,X,Z]).hom)))).obj
          g.deformationCartier.toInvertibleSheaf.obj,
      (linIso.hom ≫
          (Scheme.Modules.pullback
            ((Over.forget S).map (snd model.1.X (Over.mk (W[S,X,Z]).hom)))).map
            (eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫
              (masterBlowupCentre X Z).exceptionalDivisor.sheafι) ≫
          (Scheme.Modules.pullbackObjUnitIso
            ((Over.forget S).map (snd model.1.X (Over.mk (W[S,X,Z]).hom)))).hom =
        (Scheme.Modules.pullback
          ((Over.forget S).map (ModObj.smul (M := model.1.X) (X := Over.mk (W[S,X,Z]).hom)))).map
            (eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫
              (masterBlowupCentre X Z).exceptionalDivisor.sheafι) ≫
          (Scheme.Modules.pullbackObjUnitIso
            ((Over.forget S).map (ModObj.smul (M := model.1.X) (X := Over.mk (W[S,X,Z]).hom)))).hom) ∧
      Mono (eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫
        (masterBlowupCentre X Z).exceptionalDivisor.sheafι) ∧
      SheafOfModules.IsCoherent g.deformationCartier.toInvertibleSheaf.obj ∧
      (∀ {Y : Scheme} (f : Y ⟶ (W[S,X,Z]).left) [Flat f],
        Mono ((Scheme.Modules.pullback f).map
          (eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫
            (masterBlowupCentre X Z).exceptionalDivisor.sheafι) ≫
          (Scheme.Modules.pullbackObjUnitIso f).hom)) ∧
      (((Over.forget S).map ((λ_ (Over.mk (W[S,X,Z]).hom)).inv ≫
          (η[model.1.X] ▷ Over.mk (W[S,X,Z]).hom))) ≫
        ((Over.forget S).map (ModObj.smul (M := model.1.X) (X := Over.mk (W[S,X,Z]).hom))) =
        𝟙 (W[S,X,Z]).left) ∧
      (((Over.forget S).map ((λ_ (Over.mk (W[S,X,Z]).hom)).inv ≫
          (η[model.1.X] ▷ Over.mk (W[S,X,Z]).hom))) ≫
        ((Over.forget S).map (snd model.1.X (Over.mk (W[S,X,Z]).hom))) =
        𝟙 (W[S,X,Z]).left) ∧
      Flat (((Over.forget S).map ((α_ model.1.X model.1.X (Over.mk (W[S,X,Z]).hom)).hom ≫
          snd model.1.X (model.1.X ⊗ Over.mk (W[S,X,Z]).hom))) ≫
        ((Over.forget S).map (snd model.1.X (Over.mk (W[S,X,Z]).hom)))) := by
    intro S X Z model _ g _ hflatModel hcomapEq hflatA hflatQ
    haveI := hflatModel
    haveI := hflatA
    haveI := hflatQ
    set a : (model.1.X ⊗ W[S,X,Z]).left ⟶ (W[S,X,Z]).left :=
      (Over.forget S).map (ModObj.smul (M := model.1.X) (X := Over.mk (W[S,X,Z]).hom)) with ha
    set q : (model.1.X ⊗ W[S,X,Z]).left ⟶ (W[S,X,Z]).left :=
      (Over.forget S).map (snd model.1.X (Over.mk (W[S,X,Z]).hom)) with hq
    haveI : IsLocallyNoetherian (masterBlowupCentre X Z).blowUp :=
      (inferInstance : IsLocallyNoetherian (W[S,X,Z]).left)
    have hcoh : SheafOfModules.IsCoherent
        g.deformationCartier.toInvertibleSheaf.obj :=
      qc_finite_type_is_coherent_module _
    haveI := hflatQ
    haveI := hflatA
    have hcartQ : ((masterBlowupCentre X Z).exceptionalDivisor.comap q).IsEffectiveCartier :=
      g.deformationCartier.comap q
    have hcartA : ((masterBlowupCentre X Z).exceptionalDivisor.comap a).IsEffectiveCartier :=
      g.deformationCartier.comap a
    haveI : IsIso ((masterBlowupCentre X Z).exceptionalDivisor.pullbackSheafHom a) :=
      (masterBlowupCentre X Z).exceptionalDivisor.isIso_pullbackSheafHom a
        g.deformationCartier hcartA
    haveI : IsIso ((masterBlowupCentre X Z).exceptionalDivisor.pullbackSheafHom q) :=
      (masterBlowupCentre X Z).exceptionalDivisor.isIso_pullbackSheafHom q
        g.deformationCartier hcartQ
    set Eobj : (W[S,X,Z]).left.Modules := g.deformationCartier.toInvertibleSheaf.obj with hEobj
    set i : Eobj ⟶ 𝟙_ (W[S,X,Z]).left.Modules :=
      eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫
        (masterBlowupCentre X Z).exceptionalDivisor.sheafι with hi
    set linIso : (Scheme.Modules.pullback a).obj Eobj ≅ (Scheme.Modules.pullback q).obj Eobj :=
      eqToIso (congrArg (fun M => (Scheme.Modules.pullback a).obj M)
          g.deformationCartier.toInvertibleSheaf_obj) ≪≫
        asIso ((masterBlowupCentre X Z).exceptionalDivisor.pullbackSheafHom a) ≪≫
        eqToIso (congrArg (fun J => J.sheaf) hcomapEq) ≪≫
        (asIso ((masterBlowupCentre X Z).exceptionalDivisor.pullbackSheafHom q)).symm ≪≫
        (eqToIso (congrArg (fun M => (Scheme.Modules.pullback q).obj M)
          g.deformationCartier.toInvertibleSheaf_obj)).symm with hlinIso
    have hmapEq : ∀ {Y : Scheme} (f : Y ⟶ (W[S,X,Z]).left),
        (Scheme.Modules.pullback f).map (eqToHom g.deformationCartier.toInvertibleSheaf_obj) =
          eqToHom (congrArg (fun M => (Scheme.Modules.pullback f).obj M)
            g.deformationCartier.toInvertibleSheaf_obj) := by
      intro Y f
      have aux : ∀ {U V : (W[S,X,Z]).left.Modules} (h : U = V),
          (Scheme.Modules.pullback f).map (eqToHom h) =
            eqToHom (congrArg (fun M => (Scheme.Modules.pullback f).obj M) h) := by
        intro U V h
        cases h
        simp
      exact aux _
    have hψ : ∀ {Y : Scheme} (f : Y ⟶ (W[S,X,Z]).left),
        (Scheme.Modules.pullback f).map i ≫ (Scheme.Modules.pullbackObjUnitIso f).hom =
          eqToHom (congrArg (fun M => (Scheme.Modules.pullback f).obj M)
            g.deformationCartier.toInvertibleSheaf_obj) ≫
            (masterBlowupCentre X Z).exceptionalDivisor.pullbackSheafHom f ≫
            ((masterBlowupCentre X Z).exceptionalDivisor.comap f).sheafι := by
      intro Y f
      rw [hi]
      simp only [CategoryTheory.Functor.map_comp, hmapEq,
        Category.assoc, Scheme.IdealSheafData.pullbackSheafHom_sheafι]
    have hJ : ∀ {J₁ J₂ : (model.1.X ⊗ W[S,X,Z]).left.IdealSheafData} (h : J₁ = J₂),
        eqToHom (congrArg (fun J => J.sheaf) h) ≫ J₂.sheafι = J₁.sheafι := by
      intro J₁ J₂ h
      cases h
      exact Category.id_comp _
    have heqQ : eqToHom (congrArg (fun M => (Scheme.Modules.pullback q).obj M)
          g.deformationCartier.toInvertibleSheaf_obj).symm ≫
        eqToHom (congrArg (fun M => (Scheme.Modules.pullback q).obj M)
          g.deformationCartier.toInvertibleSheaf_obj) = 𝟙 _ := by
      have aux : ∀ {U V : (W[S,X,Z]).left.Modules} (h : U = V),
          eqToHom (congrArg (fun M => (Scheme.Modules.pullback q).obj M) h).symm ≫
            eqToHom (congrArg (fun M => (Scheme.Modules.pullback q).obj M) h) = 𝟙 _ := by
        intro U V h
        cases h
        simp
      exact aux g.deformationCartier.toInvertibleSheaf_obj
    have hlincompat : linIso.hom ≫ (Scheme.Modules.pullback q).map i ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom =
        (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom := by
      rw [hψ q, hψ a, hlinIso]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, asIso_inv, asIso_hom,
        Category.assoc]
      rw [reassoc_of% heqQ,
        reassoc_of% IsIso.inv_hom_id (f :=
          (masterBlowupCentre X Z).exceptionalDivisor.pullbackSheafHom q)]
      rw [hJ hcomapEq]
    have hψmono : ∀ {Y : Scheme} (f : Y ⟶ (W[S,X,Z]).left) [Flat f],
        Mono ((Scheme.Modules.pullback f).map i ≫ (Scheme.Modules.pullbackObjUnitIso f).hom) := by
      intro Y f _
      rw [hψ f]
      infer_instance
    have himono : Mono i := by
      rw [hi]
      infer_instance
    have huaT : ((Over.forget S).map ((λ_ (Over.mk (W[S,X,Z]).hom)).inv ≫
          (η[model.1.X] ▷ Over.mk (W[S,X,Z]).hom))) ≫ a = 𝟙 (W[S,X,Z]).left := by
      change ((((λ_ (Over.mk (W[S,X,Z]).hom)).inv ≫
          (η[model.1.X] ▷ Over.mk (W[S,X,Z]).hom)) ≫
          ModObj.smul (M := model.1.X) (X := Over.mk (W[S,X,Z]).hom)).left) =
        𝟙 (W[S,X,Z]).left
      rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
      rfl
    have huqT : ((Over.forget S).map ((λ_ (Over.mk (W[S,X,Z]).hom)).inv ≫
          (η[model.1.X] ▷ Over.mk (W[S,X,Z]).hom))) ≫ q = 𝟙 (W[S,X,Z]).left := by
      change ((((λ_ (Over.mk (W[S,X,Z]).hom)).inv ≫
          (η[model.1.X] ▷ Over.mk (W[S,X,Z]).hom)) ≫
          snd model.1.X (Over.mk (W[S,X,Z]).hom)).left) =
        𝟙 (W[S,X,Z]).left
      rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
      rfl
    have hflatRQ : Flat (((Over.forget S).map ((α_ model.1.X model.1.X (Over.mk (W[S,X,Z]).hom)).hom ≫ snd model.1.X (model.1.X ⊗ Over.mk (W[S,X,Z]).hom))) ≫ q) := by
      have hsnd1 : Flat (snd model.1.X (model.1.X ⊗ Over.mk (W[S,X,Z]).hom)).left := by
        change Flat (CategoryTheory.Limits.pullback.snd model.1.X.hom
          (model.1.X ⊗ Over.mk (W[S,X,Z]).hom).hom)
        haveI := hflatModel
        infer_instance
      have hsnd2 : Flat (snd model.1.X (Over.mk (W[S,X,Z]).hom)).left := by
        change Flat (CategoryTheory.Limits.pullback.snd model.1.X.hom
          (Over.mk (W[S,X,Z]).hom).hom)
        haveI := hflatModel
        infer_instance
      change Flat (((α_ model.1.X model.1.X (Over.mk (W[S,X,Z]).hom)).hom ≫
          snd model.1.X (model.1.X ⊗ Over.mk (W[S,X,Z]).hom)).left ≫
        (snd model.1.X (Over.mk (W[S,X,Z]).hom)).left)
      simp only [Over.comp_left]
      haveI := hsnd1
      haveI := hsnd2
      infer_instance
    exact Exists.intro linIso (And.intro hlincompat (And.intro himono
      (And.intro hcoh (And.intro hψmono (And.intro huaT (And.intro huqT hflatRQ))))))

private theorem idealLinearizationOfPullbackIso {S Y : Scheme} {G : Over S} [GrpObj G]
    (p : Y ⟶ S) [ModObj G (Over.mk p)] (Eobj : Y.Modules) (i : Eobj ⟶ 𝟙_ Y.Modules)
    (himono : Mono i) (hcoh : SheafOfModules.IsCoherent Eobj)
    (hψmono : ∀ {V : Scheme} (f : V ⟶ Y) [Flat f],
      Mono ((Scheme.Modules.pullback f).map i ≫ (Scheme.Modules.pullbackObjUnitIso f).hom))
    (hflatRQ : Flat (((Over.forget S).map ((α_ G G (Over.mk p)).hom ≫
      snd G (G ⊗ Over.mk p))) ≫ ((Over.forget S).map (snd G (Over.mk p))))) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    ∀ linIso : (Scheme.Modules.pullback a).obj Eobj ≅ (Scheme.Modules.pullback q).obj Eobj,
      linIso.hom ≫ (Scheme.Modules.pullback q).map i ≫ (Scheme.Modules.pullbackObjUnitIso q).hom =
        (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom →
      ∃ l : CoherentLinearizationGeneral (G := G) p Eobj, l.pullbackIso = linIso := by
  intro a q linIso hlincompat
  refine ⟨{ pullbackIso := linIso, isCoherent := hcoh, unit := ?_, cocycle := ?_ }, rfl⟩
  · intro a q u hua huq
    have hlincompat' : linIso.hom ≫ (Scheme.Modules.pullback q).map i ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom =
        (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom :=
      hlincompat
    refine (@hyperplaneIdealLawsAux _ _ ((G ⊗ G) ⊗ (Over.mk p)).left Eobj i a q ?_ ?_ ?_ u hua huq ?_ ?_ ?_
      linIso hlincompat' himono ?_).1
    · exact (Over.forget S).map (μ[G] ▷ Over.mk p)
    · exact (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫
        (G ◁ ModObj.smul (M := G) (X := Over.mk p)))
    · exact (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫
        snd G (G ⊗ Over.mk p))
    · change ((μ[G] ▷ Over.mk p) ≫
          ModObj.smul (M := G) (X := Over.mk p)).left =
        (((α_ G G (Over.mk p)).hom ≫
          (G ◁ ModObj.smul (M := G)
            (X := Over.mk p))) ≫
          ModObj.smul (M := G) (X := Over.mk p)).left
      rw [ModObj.mul_smul_self, Category.assoc]
    · change (((α_ G G (Over.mk p)).hom ≫
          (G ◁ ModObj.smul (M := G)
            (X := Over.mk p))) ≫
          snd G (Over.mk p)).left =
        (((α_ G G (Over.mk p)).hom ≫
          snd G (G ⊗ Over.mk p)) ≫
          ModObj.smul (M := G) (X := Over.mk p)).left
      simp only [Category.assoc, whiskerLeft_snd]
    · change ((μ[G] ▷ Over.mk p) ≫
          snd G (Over.mk p)).left =
        (((α_ G G (Over.mk p)).hom ≫
          snd G (G ⊗ Over.mk p)) ≫
          snd G (Over.mk p)).left
      simp only [Category.assoc, whiskerRight_snd, associator_hom_snd_snd]
    · exact @hψmono _ _ hflatRQ
  · intro a q m b r hma hbq hmq
    have hlincompat' : linIso.hom ≫ (Scheme.Modules.pullback q).map i ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom =
        (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom :=
      hlincompat
    have hcomp : ∀ {W0 U V : Scheme} {E : W0.Modules} {ii : E ⟶ 𝟙_ W0.Modules} (g : V ⟶ U) (f : U ⟶ W0),
        (Scheme.Modules.pullbackComp g f).inv.app E ≫
          (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map ii ≫
            (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
          (Scheme.Modules.pullbackObjUnitIso g).hom =
        (Scheme.Modules.pullback (g ≫ f)).map ii ≫ (Scheme.Modules.pullbackObjUnitIso (g ≫ f)).hom := by
      intro W0 U V E ii g f
      have hnat := (Scheme.Modules.pullbackComp g f).inv.naturality ii
      simp only [CategoryTheory.Functor.comp_map] at hnat
      simp only [CategoryTheory.Functor.map_comp, Category.assoc,
        ← Scheme.Modules.pullbackObjUnitIso_comp g f]
      rw [reassoc_of% hnat]
    have hcompHom : ∀ {W0 U V : Scheme} {E : W0.Modules} {ii : E ⟶ 𝟙_ W0.Modules} (g : V ⟶ U) (f : U ⟶ W0),
        (Scheme.Modules.pullbackComp g f).hom.app E ≫
          ((Scheme.Modules.pullback (g ≫ f)).map ii ≫
            (Scheme.Modules.pullbackObjUnitIso (g ≫ f)).hom) =
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map ii ≫
            (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
          (Scheme.Modules.pullbackObjUnitIso g).hom := by
      intro W0 U V E ii g f
      rw [← cancel_epi ((Scheme.Modules.pullbackComp g f).inv.app E)]
      simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      simp only [Category.assoc]
      exact (hcomp g f).symm
    have hcongr : ∀ {W0 Y : Scheme} {E : W0.Modules} {ii : E ⟶ 𝟙_ W0.Modules} {f₁ f₂ : Y ⟶ W0} (h : f₁ = f₂),
        (Scheme.Modules.pullbackCongr h).hom.app E ≫
          ((Scheme.Modules.pullback f₂).map ii ≫ (Scheme.Modules.pullbackObjUnitIso f₂).hom) =
        (Scheme.Modules.pullback f₁).map ii ≫ (Scheme.Modules.pullbackObjUnitIso f₁).hom := by
      intro W0 Y E ii f₁ f₂ h
      cases h
      simp [Scheme.Modules.pullbackCongr]
    haveI : Mono ((Scheme.Modules.pullback (r ≫ q)).map i ≫
        (Scheme.Modules.pullbackObjUnitIso (r ≫ q)).hom) := @hψmono _ (r ≫ q) hflatRQ
    rw [← cancel_mono ((Scheme.Modules.pullback (r ≫ q)).map i ≫
      (Scheme.Modules.pullbackObjUnitIso (r ≫ q)).hom)]
    simp only [Category.assoc]
    rw [hcongr hmq, hcompHom m q,
      ← reassoc_of% CategoryTheory.Functor.map_comp (Scheme.Modules.pullback m)
        linIso.hom ((Scheme.Modules.pullback q).map i ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom), hlincompat', hcomp m a,
      hcompHom r q,
      ← reassoc_of% CategoryTheory.Functor.map_comp (Scheme.Modules.pullback r)
        linIso.hom ((Scheme.Modules.pullback q).map i ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom), hlincompat', hcomp r a,
      hcongr hbq, hcompHom b q,
      ← reassoc_of% CategoryTheory.Functor.map_comp (Scheme.Modules.pullback b)
        linIso.hom ((Scheme.Modules.pullback q).map i ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom), hlincompat', hcomp b a,
      hcongr hma]

/-- For degeneration geometry over any base scheme whose deformation blowup is
locally Noetherian, the exceptional ideal admits a linearization commuting with
its inclusion into the structure sheaf. -/
@[blueprint "hyperplane_ideal_linearization_exists"]
theorem hyperplaneIdealLinearizationExists
    {S : Scheme} (X : Over S)
    (Z : X.left.IdealSheafData)
    (model : (Σ T : Grp (Over S), ModObj T.X Pline[S]) := standardProjectiveLineScalingAction S)
    [IsLocallyNoetherian (W[S,X,Z]).left]
    (g : degenerationGeometry X Z model) :
    let act : ModObj model.1.X W[S,X,Z] :=
      letI := g.action
      letI : IsMonHom (Iso.refl model.1.X).hom := show IsMonHom (𝟙 model.1.X) from inferInstance
      ModObj.ofIso (Iso.refl model.1.X) (masterBlowupIso X Z)
    ∃ (lin : @CoherentLinearizationGeneral S model.1.X inferInstance (W[S,X,Z]).left (W[S,X,Z]).hom act
      g.deformationCartier.toInvertibleSheaf.obj),
    letI := act
    let a := (ModObj.smul (M := model.1.X) (X := W[S,X,Z])).left
    let q := (snd model.1.X W[S,X,Z]).left
    let i : g.deformationCartier.toInvertibleSheaf.obj ⟶ 𝟙_ (W[S,X,Z]).left.Modules :=
      eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ (E[X,Z]).sheafι
    let linIso := @CoherentLinearizationGeneral.pullbackIso _ _ _ _ _ act _ lin
    linIso.hom ≫ (Scheme.Modules.pullback q).map i ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom =
      (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom := by
  have hflatStd : Flat (standardProjectiveLineScalingAction S).1.X.hom :=
    splitTorusOver_flat S (ULift (Fin 1))
  obtain ⟨e, he⟩ := g.scaling_standard
  have eO : model.1.X ≅ (standardProjectiveLineScalingAction S).1.X :=
    (CategoryTheory.Grp.forget (Over S)).mapIso e
  have hflatModel : Flat model.1.X.hom := by
    rw [← Over.w eO.hom]
    haveI := hflatStd
    infer_instance
  letI := g.action
  letI : IsMonHom (Iso.refl model.1.X).hom := show IsMonHom (𝟙 model.1.X) from inferInstance
  letI act : ModObj model.1.X W[S,X,Z] := ModObj.ofIso (Iso.refl model.1.X) (masterBlowupIso X Z)
  letI act' : ModObj model.1.X (Over.mk (W[S,X,Z]).hom) := act
  have hsmulOver : act.smul =
      (model.1.X ◁ (masterBlowupIso X Z).inv) ≫
        ModObj.smul (M := model.1.X) (X := masterBlowup X Z) ≫ (masterBlowupIso X Z).hom := by
    simp [act, ModObj.ofIso_smul]
  set a : (model.1.X ⊗ W[S,X,Z]).left ⟶ (W[S,X,Z]).left :=
    (Over.forget S).map (ModObj.smul (M := model.1.X) (X := Over.mk (W[S,X,Z]).hom)) with ha
  set q : (model.1.X ⊗ W[S,X,Z]).left ⟶ (W[S,X,Z]).left :=
    (Over.forget S).map (snd model.1.X (Over.mk (W[S,X,Z]).hom)) with hq
  have hsmulLeft : a =
      (model.1.X ◁ (masterBlowupIso X Z).inv).left ≫
        ((ModObj.smul (M := model.1.X) (X := masterBlowup X Z)).left ≫
          eqToHom (masterBlowup_left X Z)) := by
    rw [ha]
    have h := congrArg CommaMorphism.left hsmulOver
    simp only [Over.comp_left] at h
    rw [masterBlowupIso_hom_left] at h
    exact h
  have hsndOver : snd model.1.X W[S,X,Z] =
      (model.1.X ◁ (masterBlowupIso X Z).inv) ≫
        snd model.1.X (masterBlowup X Z) ≫ (masterBlowupIso X Z).hom := by
    simp
  have hsndLeft : q =
      (model.1.X ◁ (masterBlowupIso X Z).inv).left ≫
        ((snd model.1.X (masterBlowup X Z)).left ≫ eqToHom (masterBlowup_left X Z)) := by
    rw [hq]
    have h := congrArg CommaMorphism.left hsndOver
    simp only [Over.comp_left] at h
    rw [masterBlowupIso_hom_left] at h
    exact h
  have hinv : (masterBlowupCentre X Z).exceptionalDivisor.comap
        ((ModObj.smul (M := model.1.X) (X := masterBlowup X Z)).left ≫
          eqToHom (masterBlowup_left X Z)) =
      (masterBlowupCentre X Z).exceptionalDivisor.comap
        ((snd model.1.X (masterBlowup X Z)).left ≫ eqToHom (masterBlowup_left X Z)) :=
    g.deformationInvariant
  have hcomapEq : (masterBlowupCentre X Z).exceptionalDivisor.comap a =
      (masterBlowupCentre X Z).exceptionalDivisor.comap q := by
    rw [hsmulLeft, hsndLeft,
      Scheme.IdealSheafData.comap_comp _ _
        ((ModObj.smul (M := model.1.X) (X := masterBlowup X Z)).left ≫
          eqToHom (masterBlowup_left X Z)),
      Scheme.IdealSheafData.comap_comp _ _
        ((snd model.1.X (masterBlowup X Z)).left ≫ eqToHom (masterBlowup_left X Z))]
    exact congrArg (fun J => J.comap (model.1.X ◁ (masterBlowupIso X Z).inv).left) hinv
  haveI := hflatModel
  have hflatSq := equivariantActionSquares (G := model.1.X) (Z := W[S,X,Z]) (W := W[S,X,Z])
    (𝟙 W[S,X,Z])
  have hflatQ : Flat q := hflatSq.2.2.1
  have hflatA : Flat a := hflatSq.2.2.2
  set Eobj : (W[S,X,Z]).left.Modules := g.deformationCartier.toInvertibleSheaf.obj with hEobj
  set i : Eobj ⟶ 𝟙_ (W[S,X,Z]).left.Modules :=
    eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫
      (masterBlowupCentre X Z).exceptionalDivisor.sheafι with hi
  obtain ⟨linIso, hlincompat, himono, hcoh, hψmono, huaT, huqT, hflatRQ⟩ :=
    hyperplaneIdealLinearizationData X Z model g hflatModel hcomapEq hflatA hflatQ
  obtain ⟨l, hl⟩ := idealLinearizationOfPullbackIso (G := model.1.X) (W[S,X,Z]).hom
    Eobj i himono hcoh hψmono hflatRQ linIso hlincompat
  rw [← hl] at hlincompat
  exact ⟨l, hlincompat⟩

end HodgeAtoms

end

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- The ideal line of a scheme-theoretically invariant Cartier divisor inherits the
linearization of the structure sheaf. -/
theorem invariantCartierIdealLinearization {S Y : Scheme} {G : Over S} [GrpObj G]
    [Flat G.hom] [IsLocallyNoetherian Y] (p : Y ⟶ S) [ModObj G (Over.mk p)]
    {D : Y.IdealSheafData} (hD : D.IsEffectiveCartier)
    (h : D.comap (ModObj.smul (M := G) (X := Over.mk p)).left =
      D.comap (snd G (Over.mk p)).left) :
    Nonempty (CoherentLinearizationGeneral (G := G) p hD.toInvertibleSheaf.obj) := by
  have hc : SheafOfModules.IsCoherent hD.toInvertibleSheaf.obj :=
    qc_finite_type_is_coherent_module _
  rw [hD.toInvertibleSheaf_obj] at hc ⊢
  let a := (Over.forget S).map (ModObj.smul (M := G) (X := (Over.mk p)))
  let q := (Over.forget S).map (snd G (Over.mk p))
  obtain ⟨_, _, hq, ha⟩ := equivariantActionSquares (G := G) (𝟙 (Over.mk p))
  have : Flat a := ha
  have : Flat q := hq
  have hp {V : Scheme} (f : V ⟶ Y) [Flat f] : IsIso (D.pullbackSheafHom f) :=
    D.isIso_pullbackSheafHom f hD (hD.comap f)
  have hpa := hp a
  have hpq := hp q
  let φ : (Scheme.Modules.pullback a).obj D.sheaf ≅ (Scheme.Modules.pullback q).obj D.sheaf :=
    asIso (D.pullbackSheafHom a) ≪≫ eqToIso (congrArg (fun J => J.sheaf) h) ≪≫
      (asIso (D.pullbackSheafHom q)).symm
  have compat : φ.hom ≫ (Scheme.Modules.pullback q).map D.sheafι ≫
      (Scheme.Modules.pullbackObjUnitIso q).hom =
      (Scheme.Modules.pullback a).map D.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso a).hom := by
    have hi {J K : (G ⊗ (Over.mk p)).left.IdealSheafData} (e : J = K) :
        eqToHom (congrArg (fun L => L.sheaf) e) ≫ K.sheafι = J.sheafι := by
      cases e
      exact Category.id_comp _
    rw [← D.pullbackSheafHom_sheafι q, ← D.pullbackSheafHom_sheafι a]
    simp only [φ, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, eqToIso.hom,
      Category.assoc, IsIso.inv_hom_id_assoc]
    rw [hi (J := D.comap a) (K := D.comap q) h]
  let r := (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p)))
  have : Flat r := by
    have : Flat (snd G (G ⊗ (Over.mk p))).left := by
      change Flat (CategoryTheory.Limits.pullback.snd G.hom (G ⊗ (Over.mk p)).hom)
      infer_instance
    change Flat (((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p))).left)
    rw [Over.comp_left]
    infer_instance
  have hmono {V : Scheme} (f : V ⟶ Y) [Flat f] :
      Mono ((Scheme.Modules.pullback f).map D.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso f).hom) := by
    have := hp f
    rw [← D.pullbackSheafHom_sheafι]
    infer_instance
  obtain ⟨l, _⟩ := idealLinearizationOfPullbackIso (G := G) p D.sheaf D.sheafι
    inferInstance hc hmono (inferInstanceAs (Flat (r ≫ q))) φ compat
  exact ⟨l⟩

/-- Transport of an ideal-inclusion compatible linearization along an equality of sheaves. -/
private theorem linearizationCompat_of_eq {S Y : Scheme} {G : Over S} [GrpObj G]
    (p : Y ⟶ S) [ModObj G (Over.mk p)] {M K : Y.Modules} (hM : M = K)
    (inc : K ⟶ 𝟙_ Y.Modules) (l : CoherentLinearizationGeneral (G := G) p K)
    (hl : l.pullbackIso.hom ≫ (Scheme.Modules.pullback (snd G (Over.mk p)).left).map inc ≫
          (Scheme.Modules.pullbackObjUnitIso (snd G (Over.mk p)).left).hom =
        (Scheme.Modules.pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map inc ≫
          (Scheme.Modules.pullbackObjUnitIso (ModObj.smul (M := G) (X := Over.mk p)).left).hom) :
    ∃ lin : CoherentLinearizationGeneral (G := G) p M,
      lin.pullbackIso.hom ≫
          (Scheme.Modules.pullback (snd G (Over.mk p)).left).map (eqToHom hM ≫ inc) ≫
          (Scheme.Modules.pullbackObjUnitIso (snd G (Over.mk p)).left).hom =
        (Scheme.Modules.pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map
            (eqToHom hM ≫ inc) ≫
          (Scheme.Modules.pullbackObjUnitIso (ModObj.smul (M := G) (X := Over.mk p)).left).hom := by
  subst hM
  refine ⟨l, ?_⟩
  simp only [eqToHom_refl, Category.id_comp]
  exact hl

/-- The ideal line of a scheme-theoretically invariant Cartier divisor inherits a
linearization of the structure sheaf that commutes with the ideal inclusion. -/
theorem invariantCartierIdealLinearization_compat {S Y : Scheme} {G : Over S} [GrpObj G]
    [Flat G.hom] [IsLocallyNoetherian Y] (p : Y ⟶ S) [ModObj G (Over.mk p)]
    {D : Y.IdealSheafData} (hD : D.IsEffectiveCartier)
    (h : D.comap (ModObj.smul (M := G) (X := Over.mk p)).left =
      D.comap (snd G (Over.mk p)).left) :
    ∃ lin : CoherentLinearizationGeneral (G := G) p hD.toInvertibleSheaf.obj,
      lin.pullbackIso.hom ≫
          (Scheme.Modules.pullback (snd G (Over.mk p)).left).map
            (eqToHom hD.toInvertibleSheaf_obj ≫ D.sheafι) ≫
          (Scheme.Modules.pullbackObjUnitIso (snd G (Over.mk p)).left).hom =
        (Scheme.Modules.pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map
            (eqToHom hD.toInvertibleSheaf_obj ≫ D.sheafι) ≫
          (Scheme.Modules.pullbackObjUnitIso (ModObj.smul (M := G) (X := Over.mk p)).left).hom := by
  have hc : SheafOfModules.IsCoherent hD.toInvertibleSheaf.obj :=
    qc_finite_type_is_coherent_module _
  rw [hD.toInvertibleSheaf_obj] at hc
  let a := (Over.forget S).map (ModObj.smul (M := G) (X := (Over.mk p)))
  let q := (Over.forget S).map (snd G (Over.mk p))
  obtain ⟨_, _, hq, ha⟩ := equivariantActionSquares (G := G) (𝟙 (Over.mk p))
  have : Flat a := ha
  have : Flat q := hq
  have hp {V : Scheme} (f : V ⟶ Y) [Flat f] : IsIso (D.pullbackSheafHom f) :=
    D.isIso_pullbackSheafHom f hD (hD.comap f)
  have hpa := hp a
  have hpq := hp q
  let φ : (Scheme.Modules.pullback a).obj D.sheaf ≅ (Scheme.Modules.pullback q).obj D.sheaf :=
    asIso (D.pullbackSheafHom a) ≪≫ eqToIso (congrArg (fun J => J.sheaf) h) ≪≫
      (asIso (D.pullbackSheafHom q)).symm
  have compat : φ.hom ≫ (Scheme.Modules.pullback q).map D.sheafι ≫
      (Scheme.Modules.pullbackObjUnitIso q).hom =
      (Scheme.Modules.pullback a).map D.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso a).hom := by
    have hi {J K : (G ⊗ (Over.mk p)).left.IdealSheafData} (e : J = K) :
        eqToHom (congrArg (fun L => L.sheaf) e) ≫ K.sheafι = J.sheafι := by
      cases e
      exact Category.id_comp _
    rw [← D.pullbackSheafHom_sheafι q, ← D.pullbackSheafHom_sheafι a]
    simp only [φ, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, eqToIso.hom,
      Category.assoc, IsIso.inv_hom_id_assoc]
    rw [hi (J := D.comap a) (K := D.comap q) h]
  let r := (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p)))
  have : Flat r := by
    have : Flat (snd G (G ⊗ (Over.mk p))).left := by
      change Flat (CategoryTheory.Limits.pullback.snd G.hom (G ⊗ (Over.mk p)).hom)
      infer_instance
    change Flat (((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p))).left)
    rw [Over.comp_left]
    infer_instance
  have hmono {V : Scheme} (f : V ⟶ Y) [Flat f] :
      Mono ((Scheme.Modules.pullback f).map D.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso f).hom) := by
    have := hp f
    rw [← D.pullbackSheafHom_sheafι]
    infer_instance
  obtain ⟨l, hl⟩ := idealLinearizationOfPullbackIso (G := G) p D.sheaf D.sheafι
    inferInstance hc hmono (inferInstanceAs (Flat (r ≫ q))) φ compat
  exact linearizationCompat_of_eq p hD.toInvertibleSheaf_obj D.sheafι l (by rw [hl]; exact compat)


end HodgeAtoms
