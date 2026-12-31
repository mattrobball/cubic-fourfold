module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal_public.gradedStructureMap_coequifibered
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import StacksFrontier.AlgebraicGeometry.Constructions.RelativeGluingUniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing

/-!
# The zero fibre of the deformation space on affine charts

The fibre of `D(I) → 𝔸¹_X` over `t = 0` is `Spec_X(⨁ I^n / I^{n+1})`; over an affine open `W` the
inclusion of the fibre is `Spec` of the symbol map of the extended Rees algebra.
-/

public section

universe u

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Limits Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

variable {X : Scheme.{u}}

/-- The fibre over `t = 0` of the deformation space of `I` is `Spec_X(⨁ I^n / I^{n+1})` over `X`, and on
the chart of an affine open `W` its inclusion into the deformation space is the spectrum of the symbol
map of the extended Rees algebra. -/
theorem Scheme.IdealSheafData.exists_deformationSpace_fibre_charts (I : X.IdealSheafData) :
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered I)
    let E := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered I)
    ∃ e : G.glued ≅ pullback (Scheme.IdealSheafData.deformationSpace I).hom
        (AffineSpace.homOfVector (𝟙 X) fun _ => 0),
      e.hom ≫ pullback.snd _ _ = G.toBase ∧
      ∀ W : X.AffineZariskiSite, G.cover.f W ≫ e.hom ≫ pullback.fst _ _ =
        Spec.map ((Scheme.IdealSheafData.extReesSymbol I).app (op W)) ≫ E.cover.f W := by
  intro G E
  let p := pullback.snd (Scheme.IdealSheafData.deformationSpace I).hom
    (AffineSpace.homOfVector (𝟙 X) fun _ => 0)
  let F := affineZariskiSiteToInducedOpens.op ⋙ gradedPresheaf I
  let α := Scheme.IdealSheafData.extReesSymbol I
  let hmap (W : X.AffineZariskiSite) :
      G.functor.obj W ⟶ (Scheme.IdealSheafData.deformationSpace I).left :=
    Spec.map (α.app (op W)) ≫ colimit.ι E.functor W
  have hstructure (W : X.AffineZariskiSite) :
      Spec.map (α.app (op W)) ≫ E.natTrans.app W = G.natTrans.app W := by
    have hstr : (Scheme.IdealSheafData.extReesStructureMap I).app (op W) ≫ α.app (op W) =
        (Functor.whiskerLeft affineZariskiSiteToInducedOpens.op (gradedStructureMap I)).app
          (op W) := by
      have h := congrArg (fun η => η.app (op W))
        (Scheme.IdealSheafData.extReesSymbol_structureMap I)
      simpa only [NatTrans.comp_app] using h
    change Spec.map (α.app (op W)) ≫
      (Spec.map ((Scheme.IdealSheafData.extReesStructureMap I).app (op W)) ≫
        W.2.isoSpec.inv) =
      Spec.map ((Functor.whiskerLeft affineZariskiSiteToInducedOpens.op
        (gradedStructureMap I)).app (op W)) ≫ W.2.isoSpec.inv
    calc
      _ = (Spec.map (α.app (op W)) ≫
            Spec.map ((Scheme.IdealSheafData.extReesStructureMap I).app (op W))) ≫
            W.2.isoSpec.inv := (Category.assoc _ _ _).symm
      _ = Spec.map ((Scheme.IdealSheafData.extReesStructureMap I).app (op W) ≫
            α.app (op W)) ≫ W.2.isoSpec.inv :=
            congrArg (fun k => k ≫ W.2.isoSpec.inv) (Spec.map_comp _ _).symm
      _ = _ := congrArg (fun k => Spec.map k ≫ W.2.isoSpec.inv) hstr
  have hzero (W : X.AffineZariskiSite) :
      hmap W ≫ (Scheme.IdealSheafData.deformationSpace I).hom =
        (G.natTrans.app W ≫ (Scheme.AffineZariskiSite.directedCover X).f W) ≫
          (AffineSpace.homOfVector (𝟙 X) fun _ => 0) := by
    apply AffineSpace.hom_ext
    · have hbase : (hmap W ≫ (Scheme.IdealSheafData.deformationSpace I).hom) ≫
          (𝔸(PUnit.{u + 1}; X) ↘ X) =
        ((G.natTrans.app W ≫ (Scheme.AffineZariskiSite.directedCover X).f W) ≫
          (AffineSpace.homOfVector (𝟙 X) fun _ => 0)) ≫ (𝔸(PUnit.{u + 1}; X) ↘ X) := by
        have ha : (hmap W ≫ (Scheme.IdealSheafData.deformationSpace I).hom) ≫
              (𝔸(PUnit.{u + 1}; X) ↘ X) =
            Spec.map (α.app (op W)) ≫ (colimit.ι E.functor W ≫
              (Scheme.IdealSheafData.deformationSpace I).hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)) :=
          (Category.assoc (hmap W) (Scheme.IdealSheafData.deformationSpace I).hom
            (𝔸(PUnit.{u + 1}; X) ↘ X)).trans
              (Category.assoc (Spec.map (α.app (op W))) (colimit.ι E.functor W)
                ((Scheme.IdealSheafData.deformationSpace I).hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)))
        have hb : Spec.map (α.app (op W)) ≫ (colimit.ι E.functor W ≫
              (Scheme.IdealSheafData.deformationSpace I).hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)) =
            Spec.map (α.app (op W)) ≫ (E.natTrans.app W ≫
              (Scheme.AffineZariskiSite.directedCover X).f W) :=
          congrArg (fun k => Spec.map (α.app (op W)) ≫ k)
            (Scheme.IdealSheafData.deformationSpace_chart_base I W)
        have hc : Spec.map (α.app (op W)) ≫ (E.natTrans.app W ≫
              (Scheme.AffineZariskiSite.directedCover X).f W) =
            G.natTrans.app W ≫ (Scheme.AffineZariskiSite.directedCover X).f W :=
          (Category.assoc (Spec.map (α.app (op W))) (E.natTrans.app W)
            ((Scheme.AffineZariskiSite.directedCover X).f W)).symm.trans
              (congrArg (fun k => k ≫ (Scheme.AffineZariskiSite.directedCover X).f W)
                (hstructure W))
        have hd : G.natTrans.app W ≫ (Scheme.AffineZariskiSite.directedCover X).f W =
            ((G.natTrans.app W ≫ (Scheme.AffineZariskiSite.directedCover X).f W) ≫
              AffineSpace.homOfVector (𝟙 X) (fun _ => 0)) ≫ (𝔸(PUnit.{u + 1}; X) ↘ X) := by
          simp only [Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
        exact ha.trans (hb.trans (hc.trans hd))
      exact hbase
    · intro k
      have hcoord : (hmap W ≫ (Scheme.IdealSheafData.deformationSpace I).hom).appTop
          (AffineSpace.coord X k) =
        ((G.natTrans.app W ≫ (Scheme.AffineZariskiSite.directedCover X).f W) ≫
          (AffineSpace.homOfVector (𝟙 X) fun _ => 0)).appTop (AffineSpace.coord X k) := by
        have ht : (hmap W ≫ (Scheme.IdealSheafData.deformationSpace I).hom) ≫
            AffineSpace.toSpecMvPoly PUnit.{u + 1} X =
              Spec.map (Scheme.IdealSheafData.extReesParam I W ≫ α.app (op W)) := by
          calc
            _ = Spec.map (α.app (op W)) ≫ (colimit.ι E.functor W ≫
                (Scheme.IdealSheafData.deformationSpace I).hom ≫
                  AffineSpace.toSpecMvPoly PUnit.{u + 1} X) := by
                    exact (Category.assoc (hmap W) (Scheme.IdealSheafData.deformationSpace I).hom
                      (AffineSpace.toSpecMvPoly PUnit.{u + 1} X)).trans
                        (Category.assoc (Spec.map (α.app (op W))) (colimit.ι E.functor W)
                          ((Scheme.IdealSheafData.deformationSpace I).hom ≫
                            AffineSpace.toSpecMvPoly PUnit.{u + 1} X))
            _ = Spec.map (α.app (op W)) ≫ Spec.map (Scheme.IdealSheafData.extReesParam I W) :=
                  congrArg (fun k => Spec.map (α.app (op W)) ≫ k)
                    (Scheme.IdealSheafData.deformationSpace_chart_parameter I W)
            _ = _ := (Spec.map_comp _ _).symm
        let T := Scheme.IdealSheafData.extReesParam I W ≫ α.app (op W)
        have hp0 : T.hom (MvPolynomial.X k) = 0 :=
          Scheme.IdealSheafData.extReesSymbol_param I W k
        have hh := congrArg (fun q => (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} q) k) ht
        rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_apply] at hh
        have hn := Scheme.ΓSpecIso_inv_naturality T
        have hnx := congrArg (fun q => q (MvPolynomial.X k)) hn
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnx
        rw [hp0, map_zero] at hnx
        have hz : (hmap W ≫ (Scheme.IdealSheafData.deformationSpace I).hom).appTop
            (AffineSpace.coord X k) = 0 := hh.trans hnx.symm
        simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          AffineSpace.homOfVector_appTop_coord, map_zero] using hz
      exact hcoord
  let j (W : X.AffineZariskiSite) := pullback.lift (hmap W)
    (G.natTrans.app W ≫ (Scheme.AffineZariskiSite.directedCover X).f W) (hzero W)
  have hmap_natural : ∀ {W V : X.AffineZariskiSite} (f : W ⟶ V),
      G.functor.map f ≫ hmap V = hmap W := by
    intro W V f
    dsimp only [hmap]
    change Spec.map (F.map f.op) ≫ (Spec.map (α.app (op V)) ≫
      colimit.ι E.functor V) = Spec.map (α.app (op W)) ≫ colimit.ι E.functor W
    have h₁ : Spec.map (F.map f.op) ≫ Spec.map (α.app (op V)) =
        Spec.map (α.app (op V) ≫ F.map f.op) := (Spec.map_comp _ _).symm
    have h₂ : Spec.map (α.app (op V) ≫ F.map f.op) =
        Spec.map ((Scheme.IdealSheafData.extReesPresheaf I).map f.op ≫ α.app (op W)) :=
      congrArg Spec.map (α.naturality f.op).symm
    have h₃ : Spec.map ((Scheme.IdealSheafData.extReesPresheaf I).map f.op ≫ α.app (op W)) =
        Spec.map (α.app (op W)) ≫ E.functor.map f := Spec.map_comp _ _
    calc
      _ = (Spec.map (F.map f.op) ≫ Spec.map (α.app (op V))) ≫
            colimit.ι E.functor V := (Category.assoc _ _ _).symm
      _ = Spec.map ((Scheme.IdealSheafData.extReesPresheaf I).map f.op ≫ α.app (op W)) ≫
            colimit.ι E.functor V := congrArg (fun k => k ≫ colimit.ι E.functor V) (h₁.trans h₂)
      _ = Spec.map (α.app (op W)) ≫ (E.functor.map f ≫ colimit.ι E.functor V) :=
            (congrArg (fun k => k ≫ colimit.ι E.functor V) h₃).trans
              (Category.assoc _ _ _)
      _ = _ := congrArg (fun k => Spec.map (α.app (op W)) ≫ k) (colimit.w E.functor f)
  have hj : ∀ {W V : X.AffineZariskiSite} (f : W ⟶ V),
      G.functor.map f ≫ j V = j W := by
    intro W V f
    apply pullback.hom_ext
    · simpa only [j, Category.assoc, pullback.lift_fst] using hmap_natural f
    · have hn := (G.natTrans ≫
          (Scheme.AffineZariskiSite.directedCover X).functorOfLocallyDirectedHomBase).naturality f
      change G.functor.map f ≫ (G.natTrans.app V ≫
        (Scheme.AffineZariskiSite.directedCover X).f V) =
          (G.natTrans.app W ≫ (Scheme.AffineZariskiSite.directedCover X).f W) ≫ 𝟙 X at hn
      simpa only [j, Category.assoc, pullback.lift_snd, Category.comp_id] using hn
  have hjpb : ∀ W, IsPullback (G.natTrans.app W) (j W)
      ((Scheme.AffineZariskiSite.directedCover X).f W) p := by
    intro W
    let s := Spec.map (α.app (op W))
    have : IsClosedImmersion s := IsClosedImmersion.spec_of_surjective _
      (Scheme.IdealSheafData.extReesSymbol_surjective I W)
    have : Mono s := inferInstance
    have : IsOpenImmersion (colimit.ι E.functor W) := by
      change IsOpenImmersion (E.cover.f W)
      infer_instance
    have : Mono (colimit.ι E.functor W) := inferInstance
    have hjfst : j W ≫ pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
        (AffineSpace.homOfVector (𝟙 X) fun _ => 0) = hmap W :=
      pullback.lift_fst _ _ _
    have hjsnd : j W ≫ p = G.natTrans.app W ≫
        (Scheme.AffineZariskiSite.directedCover X).f W := pullback.lift_snd _ _ _
    refine IsPullback.mk' hjsnd.symm ?_ ?_
    · intro T u v huv₁ huv₂
      apply (cancel_mono s).1
      apply (cancel_mono (colimit.ι E.functor W)).1
      have hu : (u ≫ s) ≫ colimit.ι E.functor W =
          (u ≫ j W) ≫ pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
            (AffineSpace.homOfVector (𝟙 X) fun _ => 0) :=
        (Category.assoc u s (colimit.ι E.functor W)).trans
          ((congrArg (fun k => u ≫ k) hjfst).symm.trans
            (Category.assoc u (j W) (pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
              (AffineSpace.homOfVector (𝟙 X) fun _ => 0))).symm)
      have hv : (v ≫ s) ≫ colimit.ι E.functor W =
          (v ≫ j W) ≫ pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
            (AffineSpace.homOfVector (𝟙 X) fun _ => 0) :=
        (Category.assoc v s (colimit.ι E.functor W)).trans
          ((congrArg (fun k => v ≫ k) hjfst).symm.trans
            (Category.assoc v (j W) (pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
              (AffineSpace.homOfVector (𝟙 X) fun _ => 0))).symm)
      exact hu.trans ((congrArg (fun k => k ≫ pullback.fst
        (Scheme.IdealSheafData.deformationSpace I).hom
        (AffineSpace.homOfVector (𝟙 X) fun _ => 0)) huv₂).trans hv.symm)
    · intro T a b hab
      have hx : pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
            (AffineSpace.homOfVector (𝟙 X) fun _ => 0) ≫
            ((Scheme.IdealSheafData.deformationSpace I).hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)) = p := by
        calc
          _ = (pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
                (AffineSpace.homOfVector (𝟙 X) fun _ => 0) ≫
                  (Scheme.IdealSheafData.deformationSpace I).hom) ≫
                    (𝔸(PUnit.{u + 1}; X) ↘ X) := (Category.assoc _ _ _).symm
          _ = (p ≫ AffineSpace.homOfVector (𝟙 X) (fun _ => 0)) ≫
              (𝔸(PUnit.{u + 1}; X) ↘ X) :=
                congrArg (fun k => k ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)) pullback.condition
          _ = p := by simp only [Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
      have hb : (b ≫ pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
            (AffineSpace.homOfVector (𝟙 X) fun _ => 0)) ≫ E.toBase = b ≫ p := by
        calc
          _ = b ≫ (pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
              (AffineSpace.homOfVector (𝟙 X) fun _ => 0) ≫ E.toBase) := Category.assoc _ _ _
          _ = b ≫ (pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
              (AffineSpace.homOfVector (𝟙 X) fun _ => 0) ≫
                ((Scheme.IdealSheafData.deformationSpace I).hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X))) :=
                  congrArg (fun k => b ≫ (pullback.fst
                    (Scheme.IdealSheafData.deformationSpace I).hom
                    (AffineSpace.homOfVector (𝟙 X) fun _ => 0) ≫ k))
                      (Scheme.IdealSheafData.deformationSpace_base I).symm
          _ = b ≫ p := congrArg (fun k => b ≫ k) hx
      have hcone : a ≫ (Scheme.AffineZariskiSite.directedCover X).f W =
          (b ≫ pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
            (AffineSpace.homOfVector (𝟙 X) fun _ => 0)) ≫ E.toBase := hab.trans hb.symm
      let P := E.isPullback_natTrans_ι_toBase W
      let c := P.lift a (b ≫ pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
        (AffineSpace.homOfVector (𝟙 X) fun _ => 0)) hcone
      let R := (Scheme.IdealSheafData.extReesPresheaf I).obj (op W)
      let S := F.obj (op W)
      let σ : R ⟶ S := α.app (op W)
      let ev : R →+* Γ(T, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ c.appTop).hom
      have hcchart : c ≫ colimit.ι E.functor W =
          b ≫ pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
            (AffineSpace.homOfVector (𝟙 X) fun _ => 0) := P.lift_snd _ _ _
      have hcparam : c ≫ Spec.map (Scheme.IdealSheafData.extReesParam I W) =
          (b ≫ p) ≫ (AffineSpace.homOfVector (𝟙 X) (fun _ => 0) ≫
            AffineSpace.toSpecMvPoly PUnit.{u + 1} X) := by
        calc
          _ = c ≫ (colimit.ι E.functor W ≫ (Scheme.IdealSheafData.deformationSpace I).hom ≫
              AffineSpace.toSpecMvPoly PUnit.{u + 1} X) :=
                congrArg (fun k => c ≫ k)
                  (Scheme.IdealSheafData.deformationSpace_chart_parameter I W).symm
          _ = (c ≫ colimit.ι E.functor W) ≫
              ((Scheme.IdealSheafData.deformationSpace I).hom ≫
                AffineSpace.toSpecMvPoly PUnit.{u + 1} X) := (Category.assoc _ _ _).symm
          _ = (b ≫ pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
              (AffineSpace.homOfVector (𝟙 X) fun _ => 0)) ≫
                ((Scheme.IdealSheafData.deformationSpace I).hom ≫
                  AffineSpace.toSpecMvPoly PUnit.{u + 1} X) :=
                    congrArg (fun k => k ≫ ((Scheme.IdealSheafData.deformationSpace I).hom ≫
                      AffineSpace.toSpecMvPoly PUnit.{u + 1} X)) hcchart
          _ = b ≫ ((pullback.fst (Scheme.IdealSheafData.deformationSpace I).hom
              (AffineSpace.homOfVector (𝟙 X) fun _ => 0) ≫
                (Scheme.IdealSheafData.deformationSpace I).hom) ≫
                  AffineSpace.toSpecMvPoly PUnit.{u + 1} X) :=
                    (Category.assoc _ _ _).trans
                      (congrArg (fun k => b ≫ k) (Category.assoc _ _ _).symm)
          _ = b ≫ ((p ≫ AffineSpace.homOfVector (𝟙 X) (fun _ => 0)) ≫
              AffineSpace.toSpecMvPoly PUnit.{u + 1} X) :=
                congrArg (fun k => b ≫ (k ≫ AffineSpace.toSpecMvPoly PUnit.{u + 1} X))
                  pullback.condition
          _ = (b ≫ p) ≫ (AffineSpace.homOfVector (𝟙 X) (fun _ => 0) ≫
              AffineSpace.toSpecMvPoly PUnit.{u + 1} X) :=
                (congrArg (fun k => b ≫ k) (Category.assoc _ _ _)).trans
                  (Category.assoc _ _ _).symm
      have hz : (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}
          (c ≫ Spec.map (Scheme.IdealSheafData.extReesParam I W))) PUnit.unit = 0 := by
        calc
          _ = (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} ((b ≫ p) ≫
              (AffineSpace.homOfVector (𝟙 X) (fun _ => 0) ≫
                AffineSpace.toSpecMvPoly PUnit.{u + 1} X))) PUnit.unit :=
                  congrArg (fun k => (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} k) PUnit.unit)
                    hcparam
          _ = (b ≫ p).appTop ((AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}
              (AffineSpace.homOfVector (𝟙 X) (fun _ => 0) ≫
                AffineSpace.toSpecMvPoly PUnit.{u + 1} X)) PUnit.unit) :=
                  AffineSpace.toSpecMvPolyIntEquiv_comp _ _ _ _
          _ = (b ≫ p).appTop 0 := by
                rw [AffineSpace.homOfVector_toSpecMvPoly, Equiv.apply_symm_apply]
          _ = 0 := map_zero _
      let t : R := (Scheme.IdealSheafData.extReesParam I W).hom (MvPolynomial.X PUnit.unit)
      have hn := Scheme.ΓSpecIso_inv_naturality (Scheme.IdealSheafData.extReesParam I W)
      have hnx := congrArg (fun q => q (MvPolynomial.X PUnit.unit)) hn
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnx
      have hEv : ev t = 0 := by
        have heval : ev t = c.appTop ((Scheme.ΓSpecIso R).inv t) :=
          CommRingCat.comp_apply (Scheme.ΓSpecIso R).inv c.appTop t
        have hpoint : c.appTop ((Spec.map (Scheme.IdealSheafData.extReesParam I W)).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))).inv
                (MvPolynomial.X PUnit.unit))) = 0 := by
          have hc := AffineSpace.toSpecMvPolyIntEquiv_comp PUnit.{u + 1} c
            (Spec.map (Scheme.IdealSheafData.extReesParam I W)) PUnit.unit
          have hs := AffineSpace.toSpecMvPolyIntEquiv_apply PUnit.{u + 1}
            (Spec.map (Scheme.IdealSheafData.extReesParam I W)) PUnit.unit
          exact (hc.trans (congrArg (fun z => c.appTop z) hs)).symm.trans hz
        exact heval.trans ((congrArg (fun z => c.appTop z) hnx).trans hpoint)
      have hkill : RingHom.ker σ.hom ≤ RingHom.ker ev := by
        have hk : RingHom.ker σ.hom = Ideal.span {t} :=
          Scheme.IdealSheafData.extReesSymbol_ker I W PUnit.unit
        rw [hk]
        apply Ideal.span_le.mpr
        intro x hx
        have hxt : x = t := Set.mem_singleton_iff.mp hx
        subst x
        exact RingHom.mem_ker.mpr hEv
      let e := RingHom.quotientKerEquivOfSurjective
        (Scheme.IdealSheafData.extReesSymbol_surjective I W)
      let ell : T ⟶ G.functor.obj W :=
        c.liftQuotient (RingHom.ker σ.hom) hkill ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom)
      have hfactor : σ ≫ CommRingCat.ofHom e.symm.toRingHom =
          CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker σ.hom)) := by
        apply CommRingCat.hom_ext
        change e.symm.toRingHom.comp σ.hom = Ideal.Quotient.mk (RingHom.ker σ.hom)
        exact RingHom.quotientKerEquivOfSurjective_symm_comp
          (Scheme.IdealSheafData.extReesSymbol_surjective I W)
      have hell : ell ≫ s = c := by
        have hspec : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ s =
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker σ.hom))) :=
          (Spec.map_comp σ (CommRingCat.ofHom e.symm.toRingHom)).symm.trans
            (congrArg Spec.map hfactor)
        exact (Category.assoc (c.liftQuotient (RingHom.ker σ.hom) hkill)
            (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) s).trans
          ((congrArg (fun k => c.liftQuotient (RingHom.ker σ.hom) hkill ≫ k) hspec).trans
            (Scheme.Hom.liftQuotient_comp c (RingHom.ker σ.hom) hkill))
      have hell₁ : ell ≫ G.natTrans.app W = a := by
        calc
          _ = ell ≫ (s ≫ E.natTrans.app W) := congrArg (fun k => ell ≫ k) (hstructure W).symm
          _ = (ell ≫ s) ≫ E.natTrans.app W := (Category.assoc _ _ _).symm
          _ = c ≫ E.natTrans.app W := congrArg (fun k => k ≫ E.natTrans.app W) hell
          _ = a := P.lift_fst _ _ _
      have hell₂ : ell ≫ j W = b := by
        apply pullback.hom_ext
        · have hv : ell ≫ hmap W = c ≫ colimit.ι E.functor W :=
            (Category.assoc ell s (colimit.ι E.functor W)).symm.trans
              (congrArg (fun k => k ≫ colimit.ι E.functor W) hell)
          exact (Category.assoc ell (j W) (pullback.fst
              (Scheme.IdealSheafData.deformationSpace I).hom
              (AffineSpace.homOfVector (𝟙 X) fun _ => 0))).trans
            ((congrArg (fun k => ell ≫ k) hjfst).trans
              (hv.trans (P.lift_snd _ _ _)))
        · have hv : ell ≫ (G.natTrans.app W ≫
                (Scheme.AffineZariskiSite.directedCover X).f W) = b ≫ p :=
            (Category.assoc ell (G.natTrans.app W)
              ((Scheme.AffineZariskiSite.directedCover X).f W)).symm.trans
                ((congrArg (fun k => k ≫ (Scheme.AffineZariskiSite.directedCover X).f W)
                  hell₁).trans hab)
          exact (Category.assoc ell (j W) p).trans
            ((congrArg (fun k => ell ≫ k) hjsnd).trans hv)
      exact ⟨ell, hell₁, hell₂⟩
  let H : Stacks.AlgebraicGeometry.Scheme.Cover.RelativeGluingData.Gluing G :=
    { pt := _
      toBase := p
      chart := j
      chart_trans := hj
      isPullback_chart := hjpb }
  let K := Stacks.AlgebraicGeometry.Scheme.Cover.RelativeGluingData.gluingGlued G
  refine ⟨K.iso H, K.glue_toBase H, fun W => ?_⟩
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ pullback.fst _ _) (K.chart_glue H W)).trans (pullback.lift_fst _ _ _))

end HodgeAtoms
