module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relative_proj_degree_one_quotient_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_epi
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- Base change of a projective bundle respects the vanishing of tautological values: if `a`
into `F` and `b` into `G` correspond under `f^* F ≅ G`, then along a morphism to the bundle of
`G` the tautological value of `b` vanishes if and only if that of `a` does. -/
theorem projectiveBundle_pullback_vanishing {X Y : Scheme.{u}} (f : Y ⟶ X)
    (F : X.Modules) [F.IsQuasicoherent] (G : Y.Modules) [G.IsQuasicoherent]
    (e : (Scheme.Modules.pullback f).obj F ≅ G) :
    ∃ q : projectiveBundle Y G ⟶ projectiveBundle X F,
      IsPullback q (projectiveBundle.projection Y G) (projectiveBundle.projection X F) f ∧
      ∀ {A : X.Modules} {B : Y.Modules} (a : A ⟶ F) (b : B ⟶ G)
        (c : (Scheme.Modules.pullback f).obj A ≅ B),
        (Scheme.Modules.pullback f).map a ≫ e.hom = c.hom ≫ b →
        ∀ {T : Scheme.{u}} (z : T ⟶ projectiveBundle Y G),
          (Scheme.Modules.pullback z).map ((Scheme.Modules.pullback
              (projectiveBundle.projection Y G)).map b ≫
                projectiveBundle.universalQuotient Y G) = 0 ↔
            (Scheme.Modules.pullback (z ≫ q)).map ((Scheme.Modules.pullback
              (projectiveBundle.projection X F)).map a ≫
                projectiveBundle.universalQuotient X F) = 0 := by
  let D : QuasicoherentSheaf X := ⟨F, inferInstance⟩
  let D' : QuasicoherentSheaf Y := ⟨G, inferInstance⟩
  obtain ⟨φ, hφ, hm, k, hk, _⟩ :=
    projectiveBundleMap_relativeProj_square_epi f D D' e.hom
  have : Epi φ := hφ
  obtain ⟨w, ψ, hψ⟩ :=
    relativeProj_degreeOneQuotient_pullback f D D' φ e.hom hm k hk
  let r := ((gradedSymmetricAlgebra X).obj D).obj.relativeProjToBase
  let r' := ((gradedSymmetricAlgebra Y).obj D').obj.relativeProjToBase
  let ecomp : Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback r' ≅
      Scheme.Modules.pullback r ⋙ Scheme.Modules.pullback k :=
    Scheme.Modules.pullbackComp r' f ≪≫ Scheme.Modules.pullbackCongr w.symm ≪≫
      (Scheme.Modules.pullbackComp k r).symm
  have he : ecomp.hom.app D.obj ≫
        (Scheme.Modules.pullback k).map (relProjDegreeOneQuotient D) ≫ ψ =
      (Scheme.Modules.pullback r').map e.hom ≫ relProjDegreeOneQuotient D' := by
    change ((Scheme.Modules.pullbackComp r' f).hom.app D.obj ≫
      (Scheme.Modules.pullbackCongr w.symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp k r).inv.app D.obj) ≫
        (Scheme.Modules.pullback k).map (relProjDegreeOneQuotient D) ≫ ψ = _
    rw [Category.assoc, Category.assoc]
    exact hψ
  have : Epi (relProjDegreeOneQuotient D) := by
    rw [relProjDegreeOneQuotient_def]
    exact projectiveBundle.epi_universalQuotient X D.obj
  have : Epi (relProjDegreeOneQuotient D') := by
    rw [relProjDegreeOneQuotient_def]
    exact projectiveBundle.epi_universalQuotient Y D'.obj
  have : Epi ((Scheme.Modules.pullback r').map e.hom) := Functor.map_epi _ _
  have : Epi ((Scheme.Modules.pullback r').map e.hom ≫ relProjDegreeOneQuotient D') :=
    epi_comp _ _
  have : Epi ((ecomp.hom.app D.obj ≫
      (Scheme.Modules.pullback k).map (relProjDegreeOneQuotient D)) ≫ ψ) := by
    rwa [Category.assoc, he]
  have : Epi ψ := epi_of_epi
    (ecomp.hom.app D.obj ≫ (Scheme.Modules.pullback k).map (relProjDegreeOneQuotient D)) ψ
  have hψIso : IsIso ψ := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible ψ
  let ψIso :
      (Scheme.Modules.pullback k).obj
          (((gradedSymmetricAlgebra X).obj D).obj.relativeProjTwistingSheaf 1) ≅
        ((gradedSymmetricAlgebra Y).obj D').obj.relativeProjTwistingSheaf 1 :=
    @asIso _ _ _ _ ψ hψIso
  haveI : IsIso (eqToHom (QuasicoherentSheaf.pullback_obj_obj f D).symm) :=
    Iso.isIso_hom (eqToIso (QuasicoherentSheaf.pullback_obj_obj f D).symm)
  haveI : IsIso φ :=
    IsIso.of_isIso_fac_left (hh := Iso.isIso_hom e) hm
  let P : QuasicoherentSheaf Y := (QuasicoherentSheaf.pullback f).obj D
  refine ⟨k, ?_, ?_⟩
  · have h1 : IsPullback (projectiveBundle.mapOfEpi (F := P) (G := D') φ)
        (projectiveBundle.projection Y D'.obj)
        (projectiveBundle.projection Y P.obj) (𝟙 Y) := by
      apply IsPullback.of_horiz_isIso
      constructor
      rw [Category.comp_id]
      exact projectiveBundle.mapOfEpi_projection (F := P) (G := D') φ
    have h2 := h1.paste_horiz (projectiveBundle.isPullback f D).flip
    rw [Category.id_comp] at h2
    rw [hk]
    exact h2
  · intro A B a b c h T z
    let zrel : T ⟶ ((gradedSymmetricAlgebra Y).obj D').obj.relativeProj := z
    let mA := (Scheme.Modules.pullback r).map a ≫ relProjDegreeOneQuotient D
    let mB := (Scheme.Modules.pullback r').map b ≫ relProjDegreeOneQuotient D'
    have hn : ecomp.hom.app A ≫
          (Scheme.Modules.pullback k).map ((Scheme.Modules.pullback r).map a) =
        (Scheme.Modules.pullback r').map ((Scheme.Modules.pullback f).map a) ≫
          ecomp.hom.app D.obj :=
      (ecomp.hom.naturality a).symm
    have hc : ecomp.hom.app A ≫ (Scheme.Modules.pullback k).map mA ≫ ψ =
        (Scheme.Modules.pullback r').map c.hom ≫ mB := by
      dsimp only [mA, mB]
      rw [Functor.map_comp, Category.assoc _ _ ψ,
        ← Category.assoc (ecomp.hom.app A), hn, Category.assoc, he,
        ← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]
    have hA : (Scheme.Modules.pullback zrel).map mB = 0 ↔
        (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) = 0 := by
      have hmap : (Scheme.Modules.pullback zrel).map (ecomp.hom.app A) ≫
            (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) ≫
              (Scheme.Modules.pullback zrel).map ψ =
            (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback r').map c.hom) ≫
              (Scheme.Modules.pullback zrel).map mB := by
        let Z := Scheme.Modules.pullback zrel
        have h0 := congrArg Z.map hc
        have h1 := Functor.map_comp Z (ecomp.hom.app A)
          ((Scheme.Modules.pullback k).map mA ≫ ψ)
        have h2 := Functor.map_comp Z ((Scheme.Modules.pullback k).map mA) ψ
        have h3 := Functor.map_comp Z ((Scheme.Modules.pullback r').map c.hom) mB
        calc
          Z.map (ecomp.hom.app A) ≫ Z.map ((Scheme.Modules.pullback k).map mA) ≫ Z.map ψ
              = Z.map (ecomp.hom.app A) ≫ Z.map ((Scheme.Modules.pullback k).map mA ≫ ψ) := by
                rw [h2]
          _ = Z.map (ecomp.hom.app A ≫ (Scheme.Modules.pullback k).map mA ≫ ψ) := h1.symm
          _ = Z.map ((Scheme.Modules.pullback r').map c.hom ≫ mB) := h0
          _ = Z.map ((Scheme.Modules.pullback r').map c.hom) ≫ Z.map mB := h3
      haveI : IsIso ((Scheme.Modules.pullback r').map c.hom) :=
        Iso.isIso_hom ((Scheme.Modules.pullback r').mapIso c)
      haveI : IsIso ((Scheme.Modules.pullback zrel).map
          ((Scheme.Modules.pullback r').map c.hom)) :=
        Iso.isIso_hom ((Scheme.Modules.pullback zrel).mapIso
          ((Scheme.Modules.pullback r').mapIso c))
      haveI : IsIso (ecomp.hom.app A) := Iso.isIso_hom (ecomp.app A)
      haveI : IsIso ((Scheme.Modules.pullback zrel).map (ecomp.hom.app A)) :=
        Iso.isIso_hom ((Scheme.Modules.pullback zrel).mapIso (ecomp.app A))
      haveI : IsIso ((Scheme.Modules.pullback zrel).map ψ) :=
        Iso.isIso_hom ((Scheme.Modules.pullback zrel).mapIso ψIso)
      have h1 : (Scheme.Modules.pullback zrel).map mB = 0 ↔
          (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback r').map c.hom) ≫
            (Scheme.Modules.pullback zrel).map mB = 0 :=
        (Preadditive.IsIso.comp_left_eq_zero _ _).symm
      have h2 : (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback r').map c.hom) ≫
            (Scheme.Modules.pullback zrel).map mB = 0 ↔
          (Scheme.Modules.pullback zrel).map (ecomp.hom.app A) ≫
            (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) ≫
              (Scheme.Modules.pullback zrel).map ψ = 0 := by
        constructor
        · intro hh; rwa [← hmap] at hh
        · intro hh; rwa [hmap] at hh
      have h3 : (Scheme.Modules.pullback zrel).map (ecomp.hom.app A) ≫
            (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) ≫
              (Scheme.Modules.pullback zrel).map ψ = 0 ↔
          (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) ≫
            (Scheme.Modules.pullback zrel).map ψ = 0 :=
        Preadditive.IsIso.comp_left_eq_zero _ _
      have h4 : (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) ≫
            (Scheme.Modules.pullback zrel).map ψ = 0 ↔
          (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) = 0 :=
        Preadditive.IsIso.comp_right_eq_zero _ _
      exact h1.trans (h2.trans (h3.trans h4))
    have hB : (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) = 0 ↔
        (Scheme.Modules.pullback (zrel ≫ k)).map mA = 0 := by
      let compZK := Scheme.Modules.pullbackComp zrel k
      let src := (Scheme.Modules.pullback r).obj A
      let dst := ((gradedSymmetricAlgebra X).obj D).obj.relativeProjTwistingSheaf 1
      haveI : IsIso (compZK.hom.app dst) := Iso.isIso_hom (compZK.app dst)
      haveI : IsIso (compZK.hom.app src) := Iso.isIso_hom (compZK.app src)
      have hnat : (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) ≫
            compZK.hom.app dst = compZK.hom.app src ≫
            (Scheme.Modules.pullback (zrel ≫ k)).map mA :=
        compZK.hom.naturality mA
      have h1 : (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) = 0 ↔
          (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) ≫
            compZK.hom.app dst = 0 :=
        (Preadditive.IsIso.comp_right_eq_zero _ (compZK.hom.app dst)).symm
      have h2 : (Scheme.Modules.pullback zrel).map ((Scheme.Modules.pullback k).map mA) ≫
            compZK.hom.app dst = 0 ↔ compZK.hom.app src ≫
            (Scheme.Modules.pullback (zrel ≫ k)).map mA = 0 := by
        constructor
        · intro hh; rwa [hnat] at hh
        · intro hh; rwa [← hnat] at hh
      have h3 : compZK.hom.app src ≫
            (Scheme.Modules.pullback (zrel ≫ k)).map mA = 0 ↔
          (Scheme.Modules.pullback (zrel ≫ k)).map mA = 0 :=
        Preadditive.IsIso.comp_left_eq_zero _ _
      exact h1.trans (h2.trans h3)
    have hmA : mA = (Scheme.Modules.pullback (projectiveBundle.projection X F)).map a ≫
        projectiveBundle.universalQuotient X F := by
      dsimp only [mA]
      rw [relProjDegreeOneQuotient_def]
      rfl
    have hmB : mB = (Scheme.Modules.pullback (projectiveBundle.projection Y G)).map b ≫
        projectiveBundle.universalQuotient Y G := by
      dsimp only [mB]
      rw [relProjDegreeOneQuotient_def]
      rfl
    rw [← hmB, ← hmA]
    exact hA.trans hB

end HodgeAtoms.Stack
