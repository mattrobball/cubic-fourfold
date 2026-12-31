module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1_twistPullbackIso
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1_twistPullbackIso.api

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open ProjectiveBundles.projectiveBundle

namespace HodgeAtoms

open GradedQuasicoherentAlgebra

/-- The base-change comparison carries the fraction a/1 to the fraction
of the pulled-back section, as checked on the chart over V. -/
private theorem twistBaseChangeSection {X Y : Scheme.{u}} (c : X ⟶ Y)
    (A : GradedQuasicoherentAlgebra Y) (U : Y.AffineZariskiSite)
    (V : X.AffineZariskiSite) (hV : V.toOpens ≤ c ⁻¹ᵁ U.toOpens)
    (s : Γ(A.obj.X 1, U.toOpens)) :
    let B := (GradedQuasicoherentAlgebra.pullback c).obj A
    let f := relativeProjPullbackHom A c
    let D := A.obj.relativeProjToBase ⁻¹ᵁ U.toOpens
    let W := B.obj.relativeProjToBase ⁻¹ᵁ V.toOpens
    ∀ hW : W ≤ f ⁻¹ᵁ D,
      (relativeProjPullbackTwistingSheafHom A c 1).app W
        (f.pullbackSectionsLE (A.obj.relativeProjTwistingSheaf 1) D W hW
          ((A.obj.relativeProjToTwistingSheaf Nat.cast_one).app U.toOpens s)) =
      (B.obj.relativeProjToTwistingSheaf Nat.cast_one).app V.toOpens
        ((eqToHom (pullback_obj_obj_X c A 1).symm).app V.toOpens
          (c.pullbackSectionsLE (A.obj.X 1) U.toOpens V.toOpens hV s)) := by
  intro B f D W hW
  let M := A.obj.relativeProjTwistingSheaf 1
  let t : Γ(M, D) := (A.obj.relativeProjToTwistingSheaf Nat.cast_one).app U.toOpens s
  let L := Proj.twistingSheaf (B.obj.gradedSectionsGrading V.toOpens) 1
  let k := B.obj.relativeProjCover.f V
  let T := (Scheme.Modules.pushforward k).obj L
  let q : (Scheme.Modules.pullback f).obj M ⟶ T :=
    relativeProjPullbackTwistingSheafHom A c 1 ≫ (B.obj.relativeProjTwistingSheafGlueData 1).π V
  have hq : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M T q =
      A.relativeProjTwistingSheafChartHom c 1 hV :=
    (congrArg ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M T)
      (A.relativeProjPullbackTwistingSheafHom_π c 1 hV)).trans (Equiv.apply_symm_apply _ _)
  have ht : q.app (f ⁻¹ᵁ D) (f.pullbackSections M D t) =
      (A.relativeProjTwistingSheafChartHom c 1 hV).app D t :=
    (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply f q D t).symm.trans
      (congrArg (fun a ↦ a.app D t) hq)
  apply ((B.obj.relativeProjTwistingSheafGlueData 1).bijective_π_app
    (B.obj.bijective_relativeProjTwistingSheafGlueData_map_app 1)
    (B.obj.relativeProjToBase_preimage V).le).injective
  refine Eq.trans ?_ (CommMon.π_app_relativeProjToTwistingSheaf_app B.obj Nat.cast_one V _).symm
  refine (congrArg (q.app W) (f.pullbackSectionsLE_apply M D W hW t)).trans ?_
  refine (Scheme.Modules.Hom.naturality_apply q (homOfLE hW) _).trans ?_
  refine (congrArg (T.presheaf.map (homOfLE hW).op)
    (ht.trans (A.relativeProjTwistingSheafChartHom_app_apply c 1 hV D t))).trans ?_
  let ρ := A.pullbackGradedSectionsGradedHom c hV
  let hρ := A.irrelevant_le_map_pullbackGradedSectionsGradedHom c hV U.property V.property
  have hπ := CommMon.π_app_relativeProjToTwistingSheaf_app A.obj Nat.cast_one U s
  refine (congrArg (fun z ↦ L.presheaf.map (homOfLE (k.preimage_mono hW)).op
    (L.presheaf.map (eqToHom (congrArg (fun a ↦ a ⁻¹ᵁ D)
      (A.relativeProjCover_f_relativeProjPullbackHom c V U hV))).op
      ((Proj.twistingSheafMap ρ hρ 1).app (A.obj.relativeProjCover.f U ⁻¹ᵁ D) z))) hπ).trans ?_
  refine (congrArg (fun z ↦ L.presheaf.map (homOfLE (k.preimage_mono hW)).op
    (L.presheaf.map (eqToHom (congrArg (fun a ↦ a ⁻¹ᵁ D)
      (A.relativeProjCover_f_relativeProjPullbackHom c V U hV))).op z))
    (Proj.twistingSheafMap_app_toTwistingSheaf ρ hρ (A.obj.relativeProjCover.f U ⁻¹ᵁ D)
      Nat.cast_one ⟨DirectSum.of _ 1 s, A.obj.of_mem_gradedSectionsGrading 1 s⟩)).trans ?_
  refine (congrArg (L.presheaf.map (homOfLE (k.preimage_mono hW)).op)
    (Proj.res_toTwistingSheaf _ _ _)).trans ?_
  refine (Proj.res_toTwistingSheaf _ _ _).trans ?_
  exact congrArg _ (Subtype.ext ((A.pullbackGradedSectionsGradedHom_apply c hV _).trans
    (A.pullbackGradedSections_of c hV 1 s)))

/-- Evaluate the graded map comparison over the entire chart upstairs. -/
private theorem twistMapSection {X : Scheme.{u}} {B C : GradedQuasicoherentAlgebra X}
    (φ : B.obj ⟶ C.obj) [IsIso φ] (V : X.AffineZariskiSite) (b : Γ(B.obj.X 1, V.toOpens)) :
    let hφ := fun (U : X.Opens) (_ : IsAffineOpen U) ↦ CommMon.irrelevant_le_map_of_isIso φ U
    let i := CommMon.relativeProjMap φ hφ
    let D := B.obj.relativeProjToBase ⁻¹ᵁ V.toOpens
    let W := C.obj.relativeProjToBase ⁻¹ᵁ V.toOpens
    ∀ hW : W ≤ i ⁻¹ᵁ D,
      (CommMon.relativeProjTwistingSheafMap φ hφ 1).app W
        (i.pullbackSectionsLE (B.obj.relativeProjTwistingSheaf 1) D W hW
          ((B.obj.relativeProjToTwistingSheaf Nat.cast_one).app V.toOpens b)) =
      (C.obj.relativeProjToTwistingSheaf Nat.cast_one).app V.toOpens
        ((φ.hom.hom 1).app V.toOpens b) := by
  intro hφ i D W hW
  let M := B.obj.relativeProjTwistingSheaf 1
  let N := C.obj.relativeProjTwistingSheaf 1
  let t : Γ(M, D) := (B.obj.relativeProjToTwistingSheaf Nat.cast_one).app V.toOpens b
  let u : Γ(N, W) := (C.obj.relativeProjToTwistingSheaf Nat.cast_one).app V.toOpens
    ((φ.hom.hom 1).app V.toOpens b)
  let q := CommMon.relativeProjTwistingSheafMap φ hφ 1
  refine (congrArg (q.app W) (i.pullbackSectionsLE_apply M D W hW t)).trans ?_
  refine (Scheme.Modules.Hom.naturality_apply q (homOfLE hW) _).trans ?_
  refine (congrArg (N.presheaf.map (homOfLE hW).op)
    (CommMon.relativeProjTwistingSheafMap_app_pullbackSections_relativeProjToTwistingSheaf
      φ hφ 1 Nat.cast_one V b)).trans ?_
  have cancel {S : Scheme.{u}} (L : S.Modules) {E E' : S.Opens} (h : E = E') (x : Γ(L, E')) :
      L.presheaf.map (homOfLE h.ge).op (L.presheaf.map (homOfLE h.le).op x) = x := by
    subst E
    simp
  exact cancel N (CommMon.relativeProjMap_preimage_relativeProjToBase_preimage φ hφ V.toOpens) u

/-- Under the degree-one identifications the graded symmetric algebra
comparison acts by the canonical pullback identification. -/
private theorem twistDegreeOne {X Y : Scheme.{u}} (c : X ⟶ Y)
    (F : QuasicoherentSheaf Y) :
    (Scheme.Modules.pullback c).map (gradedSymmetricAlgebraXOneIso F).inv ≫
        eqToHom (pullback_obj_obj_X c ((gradedSymmetricAlgebra Y).obj F) 1).symm ≫
        (pullbackGradedSymmetricAlgebraIso c F).hom.hom.hom.hom 1 =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj c F).symm ≫
        (gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback c).obj F)).inv := by
  have gen {S : Scheme.{u}} (G : QuasicoherentSheaf S) :
      ((gradedSymmetricAlgebraDegreeOneIso S).inv.app G).hom =
        (gradedSymmetricAlgebraXOneIso G).inv ≫
          eqToHom (degree_obj_obj ((gradedSymmetricAlgebra S).obj G) 1).symm := by
    rw [gradedSymmetricAlgebraDegreeOneIso_inv_app_hom, gradedSymmetricAlgebraXOneIso_inv]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm
  have h : pullbackDegreeOneSymmetricAlgebra c F ≫
      degreeOne.map (pullbackGradedSymmetricAlgebraIso c F).hom =
      (gradedSymmetricAlgebraDegreeOneIso X).inv.app ((QuasicoherentSheaf.pullback c).obj F) := by
    refine (Iso.eq_comp_inv (degreeOne.mapIso (pullbackGradedSymmetricAlgebraIso c F))).mp ?_
    rw [Functor.mapIso_inv, pullbackGradedSymmetricAlgebraIso_inv]
    exact (symmetricAlgebraPullbackToPullback_degreeOne c F).symm
  have h' := congrArg InducedCategory.Hom.hom h
  dsimp only [pullbackDegreeOneSymmetricAlgebra] at h'
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    degree_map_hom, QuasicoherentSheaf.pullback_map_hom, pullbackDegreeIso_inv_app_hom,
    gen, gen] at h'
  erw [Functor.map_comp, eqToHom_map] at h'
  -- Cancel the transports between the underlying sheaves of the degree functor
  -- and the graded pieces before specializing back to symmetric algebras.
  have cancel {P P' R R₁ R₂ R₃ R₄ S S' : X.Modules}
      (e : P' = P) (a : P ⟶ R) (e₁ : R = R₁) (e₂ : R₁ = R₂)
      (e₃ : R₂ = R₃) (e₄ : R₃ = R₄) (b : R₄ ⟶ S) (e₅ : S = S') (d : P' ⟶ S)
      (h : ((eqToHom e ≫ (a ≫ eqToHom e₁) ≫ eqToHom e₂) ≫ eqToHom e₃) ≫
          eqToHom e₄ ≫ b ≫ eqToHom e₅ = d ≫ eqToHom e₅) :
      a ≫ eqToHom (e₁.trans (e₂.trans (e₃.trans e₄))) ≫ b = eqToHom e.symm ≫ d := by
    subst P' R₁ R₂ R₃ R₄ S'
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
  exact cancel _ _ _ _ _ _ _ _ _ h'

/-- Compare two section values after restricting to inverse images of
affine opens of the new base. -/
private theorem twistSectionExt {X Y P Q : Scheme.{u}} (c : X ⟶ Y) (f : P ⟶ Q)
    (p : Q ⟶ Y) (r : P ⟶ X) (w : f ≫ p = r ≫ c)
    {F : Y.Modules} {G : X.Modules} {M : Q.Modules} {L : P.Modules}
    (α : (Scheme.Modules.pullback f).obj M ⟶ L)
    (a : (Scheme.Modules.pullback c).obj F ⟶ G)
    (β : (Scheme.Modules.pullback r).obj G ⟶ L)
    (U : Y.Opens) (s : Γ(F, U)) (t : Γ(M, p ⁻¹ᵁ U))
    (h : ∀ (V : X.AffineZariskiSite) (hV : V.toOpens ≤ c ⁻¹ᵁ U)
      (hW : r ⁻¹ᵁ V.toOpens ≤ f ⁻¹ᵁ (p ⁻¹ᵁ U)),
      α.app _ (f.pullbackSectionsLE M _ _ hW t) =
        β.app _ (r.pullbackSections G V.toOpens
          (a.app _ (c.pullbackSectionsLE F U V.toOpens hV s)))) :
    α.app _ (f.pullbackSections M (p ⁻¹ᵁ U) t) =
      ((Scheme.Modules.pullbackCongr w).hom.app F ≫
        (Scheme.Modules.pullbackComp r c).inv.app F ≫
        (Scheme.Modules.pullback r).map a ≫ β).app _ ((f ≫ p).pullbackSections F U s) := by
  have ext {D : P.Opens} (e : D = r ⁻¹ᵁ (c ⁻¹ᵁ U)) (x y : Γ(L, D))
      (he : ∀ (V : X.Opens) (_ : IsAffineOpen V) (_ : V ≤ c ⁻¹ᵁ U)
        (l : r ⁻¹ᵁ V ≤ D), L.presheaf.map (homOfLE l).op x =
          L.presheaf.map (homOfLE l).op y) : x = y := by
    subst D
    exact Scheme.Modules.sections_ext_of_isAffineOpen
      (M := (Scheme.Modules.pushforward r).obj L) (V := c ⁻¹ᵁ U)
      (fun V hV hVU ↦ he V hV hVU (r.preimage_mono hVU))
  refine ext (congrArg (fun k ↦ k ⁻¹ᵁ U) w) _ _ fun V hV l m ↦ ?_
  let W := r ⁻¹ᵁ V
  let q := (Scheme.Modules.pullbackCongr w).hom.app F
  let b := (Scheme.Modules.pullbackComp r c).inv.app F ≫ (Scheme.Modules.pullback r).map a
  refine (Scheme.Modules.Hom.naturality_apply α (homOfLE m) _).symm.trans ?_
  refine (congrArg (α.app W) (f.pullbackSectionsLE_apply M (p ⁻¹ᵁ U) W m t).symm).trans ?_
  refine (h ⟨V, hV⟩ l m).trans ?_
  symm
  refine (Scheme.Modules.Hom.naturality_apply (q ≫ b ≫ β) (homOfLE m) _).symm.trans ?_
  refine (congrArg ((q ≫ b ≫ β).app W)
    ((f ≫ p).pullbackSectionsLE_apply F U W m s).symm).trans ?_
  refine congrArg (β.app W) ?_
  refine (congrArg (b.app W) ((f ≫ p).pullbackSectionsLE_congr F U W m w s)).trans ?_
  exact (c.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE F U r V l a le_rfl s).trans
    (r.pullbackSectionsLE_self G V _)

/-- Pulling the universal quotient of `F` back along `pullbackHom` and applying the sealed
twist comparison recovers the universal quotient of the pullback of `F`, up to the
composition comparison for `pullbackHom ≫ projection`. -/
@[blueprint "sections_map_pulls_O1_pullbackHom_UQ"]
theorem sectionsMapPullsO1_pullbackHom_UQ {X Y : Scheme.{u}} (c : X ⟶ Y)
    (F : QuasicoherentSheaf Y) :
    (Scheme.Modules.pullbackComp (pullbackHom c F) (projection Y F.obj)).inv.app F.obj ≫
        (Scheme.Modules.pullback (pullbackHom c F)).map (universalQuotient Y F.obj) ≫
          (sectionsMapPullsO1_twistPullbackIso c F).hom =
      (Scheme.Modules.pullbackCongr (pullbackHom_projection c F)).hom.app F.obj ≫
        (Scheme.Modules.pullbackComp (projection X ((QuasicoherentSheaf.pullback c).obj F).obj) c).inv.app
            F.obj ≫
          (Scheme.Modules.pullback
              (projection X ((QuasicoherentSheaf.pullback c).obj F).obj)).map
            (eqToHom (QuasicoherentSheaf.pullback_obj_obj c F).symm) ≫
            universalQuotient X ((QuasicoherentSheaf.pullback c).obj F).obj := by
  refine Scheme.Modules.pullback_hom_ext_of_isAffineOpen fun U hU s ↦ ?_
  refine (Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections
    (pullbackHom c F) (projection Y F.obj) (universalQuotient Y F.obj)
    (sectionsMapPullsO1_twistPullbackIso c F).hom U s).trans ?_
  refine (congrArg (fun t ↦ (sectionsMapPullsO1_twistPullbackIso c F).hom.app _
    ((pullbackHom c F).pullbackSections (twistingSheaf Y F.obj 1).obj
      (projection Y F.obj ⁻¹ᵁ U) t))
    (universalQuotient_app_pullbackSections Y F.obj U s)).trans ?_
  let A := (gradedSymmetricAlgebra Y).obj F
  let B := (GradedQuasicoherentAlgebra.pullback c).obj A
  let F' := (QuasicoherentSheaf.pullback c).obj F
  let C := (gradedSymmetricAlgebra X).obj F'
  let φ : B.obj ⟶ C.obj := (pullbackGradedSymmetricAlgebraIso c F).hom.hom
  let hφ := fun (D : X.Opens) (_ : IsAffineOpen D) ↦ CommMon.irrelevant_le_map_of_isIso φ D
  let i := CommMon.relativeProjMap φ hφ
  let g := relativeProjPullbackHom A c
  let r := C.obj.relativeProjToBase
  let p := A.obj.relativeProjToBase
  let e : (Scheme.Modules.pullback c).obj F.obj ⟶ (F'.obj : X.Modules) :=
    eqToHom (QuasicoherentSheaf.pullback_obj_obj c F).symm
  let a := (gradedSymmetricAlgebraXOneIso F).inv
  refine twistSectionExt c (pullbackHom c F) p r (pullbackHom_projection c F)
    (sectionsMapPullsO1_twistPullbackIso c F).hom e (universalQuotient X F'.obj)
    U s ((A.obj.relativeProjToTwistingSheaf Nat.cast_one).app U (a.app U s)) ?_
  intro V l m
  let D := B.obj.relativeProjToBase ⁻¹ᵁ V.toOpens
  let W := r ⁻¹ᵁ V.toOpens
  have hD : D ≤ g ⁻¹ᵁ (p ⁻¹ᵁ U) :=
    (B.obj.relativeProjToBase.preimage_mono l).trans
      (congrArg (fun k ↦ k ⁻¹ᵁ U) (A.relativeProjPullbackHom_relativeProjToBase c)).ge
  have hW : W ≤ i ⁻¹ᵁ D :=
    (CommMon.relativeProjMap_preimage_relativeProjToBase_preimage φ hφ V.toOpens).ge
  let b := eqToHom (pullback_obj_obj_X c A 1).symm
  let t := c.pullbackSectionsLE F.obj U V.toOpens l s
  let z := b.app V.toOpens
    (c.pullbackSectionsLE (A.obj.X 1) U V.toOpens l (a.app U s))
  have hz : (φ.hom.hom 1).app V.toOpens z =
      (gradedSymmetricAlgebraXOneIso F').inv.app V.toOpens (e.app V.toOpens t) := by
    refine (congrArg (fun x ↦ (φ.hom.hom 1).app V.toOpens (b.app V.toOpens x))
      (c.pullbackSectionsLE_naturality F.obj U V.toOpens l a s).symm).trans ?_
    exact congrArg (fun k ↦ Scheme.Modules.Hom.app k V.toOpens t) (twistDegreeOne c F)
  refine (sectionsMapPullsO1_twistPullbackIso_app c F (p ⁻¹ᵁ U) D W m hD hW _).trans ?_
  refine (congrArg (fun x ↦ (CommMon.relativeProjTwistingSheafMap φ hφ 1).app W
    (i.pullbackSectionsLE (B.obj.relativeProjTwistingSheaf 1) D W hW x))
    (twistBaseChangeSection c A ⟨U, hU⟩ V l (a.app U s) hD)).trans ?_
  refine (twistMapSection (B := B) (C := C) φ V z hW).trans ?_
  exact (congrArg ((C.obj.relativeProjToTwistingSheaf Nat.cast_one).app V.toOpens) hz).trans
    (universalQuotient_app_pullbackSections X F'.obj V.toOpens (e.app V.toOpens t)).symm

end HodgeAtoms
