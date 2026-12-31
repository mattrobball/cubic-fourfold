module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.divisorIndex
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_specialization.api

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G₁" => Grp.X T₀

theorem seidelEndMotion_qepi_two (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) :
    let t := ClosedPointAction.pointsEquiv.symm (Units.mk0 (2 : ℂ) (by norm_num))
      let a := ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
      ∃ (ca : i.left ≫ a = 𝟙 _ ≫ i.left)
        (cb : i.left ≫ 𝟙 Y.scheme = 𝟙 _ ≫ i.left),
        let M : F.scheme.Modules := i.left.conormal.obj
        let A : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap ca
        let B : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap cb
        Epi (A - B) := by
  classical
  -- Setup from `IsNormalWeightDecomposition`, as in `bigJFixed_normal_correction`.
  letI instTriv : ModObj G₁ (Over.mk F.over.hom) := ModObj.trivialAction _ _
  letI instAction : ModObj (T₀).X (Over.mk Y.over.hom) := inferInstanceAs (ModObj (T₀).X Y.over)
  have hFlat : Flat (T₀).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  have hNoeth : IsLocallyNoetherian F.scheme := LocallyOfFiniteType.isLocallyNoetherian F.over.hom
  obtain ⟨hi, he, hC, hD⟩ := bigJFixed_normal_motion_unpack Y F i V hV
  haveI : Flat (T₀).X.hom := hFlat
  haveI : IsLocallyNoetherian F.scheme := hNoeth
  haveI : IsLocallyNoetherian F.over.left := hNoeth
  letI : IsLocallyNoetherian (Over.mk F.over.hom).left := hNoeth
  let i' : Over.mk F.over.hom ⟶ Over.mk Y.over.hom := i
  haveI : IsClosedImmersion i'.left := hi
  let Nd : F.scheme.Modules :=
    (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i'.left).obj, hC⟩).obj
  let L : CoherentLinearizationGeneral (G := G₁) F.over.hom Nd :=
    equivariantNormalLinearization (G := (T₀).X) i' hC
  let D : CharacterWeightDecomposition F.over.hom Nd L rfl :=
    @CharacterWeightDecomposition.ofLinearization ℂ _ F.scheme F.over.hom instTriv Nd L rfl
  obtain ⟨hzero', hiso'⟩ := hD
  -- The point `t` with `pointsEquiv t = 2` and its two commutative squares.
  let t : 𝟙_ (Over S) ⟶ (T₀).X :=
    ClosedPointAction.pointsEquiv.symm (Units.mk0 2 (by norm_num))
  have ht : ClosedPointAction.pointsEquiv t = Units.mk0 (2 : ℂ) (by norm_num) := by
    simp [t]
  let a : Y.scheme ⟶ Y.scheme :=
    ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
  have hca : i.left ≫ a = 𝟙 F.scheme ≫ i.left := by
    letI : ModObj (T₀).X F.over := instTriv
    let mY : Y.over ⟶ (T₀).X := SemiCartesianMonoidalCategory.toUnit Y.over ≫ t
    let mF : F.over ⟶ (T₀).X := SemiCartesianMonoidalCategory.toUnit F.over ≫ t
    have hμ : i ≫ mY = mF := by
      show i ≫ (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) =
        SemiCartesianMonoidalCategory.toUnit F.over ≫ t
      rw [← Category.assoc]
      congr 1
      ext
      simp [Over.toUnit_left, i.w]
    have hlift : i ≫ CartesianMonoidalCategory.lift mY (𝟙 Y.over) =
        CartesianMonoidalCategory.lift mF i := by
      rw [← CartesianMonoidalCategory.lift_comp_fst_snd
        (i ≫ CartesianMonoidalCategory.lift mY (𝟙 Y.over))]
      congr 1
      · simp [CartesianMonoidalCategory.lift_fst, hμ]
      · simp [CartesianMonoidalCategory.lift_snd]
    have htriv : mF • (𝟙 F.over) = 𝟙 F.over := by
      rw [CategoryTheory.Hom.smul_def]
      have hsmF : ModObj.smul (M := (T₀).X) (X := F.over) = snd (T₀).X F.over := rfl
      rw [hsmF]
      simp
    have hOver : i ≫ (mY • (𝟙 Y.over)) = 𝟙 F.over ≫ i := by
      calc i ≫ (mY • (𝟙 Y.over))
          = CartesianMonoidalCategory.lift mF i ≫ (ModObj.smul (M := (T₀).X) (X := Y.over)) := by
            rw [CategoryTheory.Hom.smul_def, ← Category.assoc, hlift]
        _ = mF • i := (CategoryTheory.Hom.smul_def F.over mF i).symm
        _ = mF • (𝟙 F.over ≫ i) := by rw [Category.id_comp]
        _ = (mF • (𝟙 F.over)) ≫ i := by exact (IsModHom.map_smul ..).symm
        _ = 𝟙 F.over ≫ i := by rw [htriv]
    exact congrArg Over.Hom.left hOver
  have hcb : i.left ≫ 𝟙 Y.scheme = 𝟙 F.scheme ≫ i.left := by simp
  have hz : ∀ s : 𝟙_ (Over S) ⟶ (T₀).X,
      (((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left ≫
        (ModObj.smul (M := (T₀).X) (X := Over.mk F.over.hom)).left) = 𝟙 F.scheme := by
    intro s
    have h : ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)) ≫
        snd (T₀).X (Over.mk F.over.hom) = 𝟙 (Over.mk F.over.hom) := by simp
    have h2 := congrArg Over.Hom.left h
    have hsm : ModObj.smul (M := (T₀).X) (X := Over.mk F.over.hom) =
        snd (T₀).X (Over.mk F.over.hom) := rfl
    rw [hsm]
    exact h2
  -- Character evaluation at a point.
  have hchar : ∀ (s : 𝟙_ (Over S) ⟶ G₁) (b : ℤ),
      s.left.appTop ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1)) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
          (((ClosedPointAction.pointsEquiv s).val) ^ b) := by
    intro s b
    have hbridge : s.left.appTop ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1)) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
          ((ClosedPointAction.firstStage s).ofConv
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1)) := by
      have hcastgen : ∀ {X Y : Scheme.{0}} (e : X = Y) (x : Γ(Y, ⊤)),
          (e.symm ▸ x) = (eqToHom e).appTop x :=
        fun e x => (appTop_eqToHom_transport e x).symm
      have hcast : ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
          (Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1)) =
          (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
              (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1)) :=
        hcastgen _ _
      rw [hcast]
      have hcomp : s.left.appTop ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
              (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))) =
          (s.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
              (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1)) := by
        simpa using (appTop_comp_assoc s.left (eqToHom _) (𝟙 _) _).symm
      rw [hcomp]
      have hmap : s.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1))) =
          Spec.map (CommRingCat.ofHom
            (ClosedPointAction.firstStage s).ofConv.toRingHom) := by
        have h1 := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
          (R := ℂ) (A := ℂ) (TauCeti.SplitTorus.characterGroup (Fin 1))
          (p := ((CategoryTheory.yonedaMon.obj (.mk G₁)).mapIso
            ClosedPointAction.baseIso.op).monCatIsoToMulEquiv s)
        have hp : (((CategoryTheory.yonedaMon.obj (.mk G₁)).mapIso
            ClosedPointAction.baseIso.op).monCatIsoToMulEquiv s).left = s.left := by
          show ((ClosedPointAction.baseIso (R := ℂ)).hom ≫ s).left = s.left
          rw [Over.comp_left]
          have hε : (ClosedPointAction.baseIso (R := ℂ)).hom.left = 𝟙 _ := by
            simp [ClosedPointAction.baseIso]
            exact AlgebraicGeometry.η_algSpec_left
          rw [hε, Category.id_comp]
        rw [hp] at h1
        exact h1
      rw [hmap]
      rw [AlgebraicGeometry.Spec.map_appTop]
      simp only [ConcreteCategory.comp_apply]
      congr 1
      exact congrArg (CommRingCat.ofHom
        (ClosedPointAction.firstStage s).ofConv.toRingHom) (Iso.hom_inv_id_apply _ _)
    have hmono := ClosedPointAction.monomial_pullback (ClosedPointAction.pointsEquiv s)
      (Finsupp.single (0 : Fin 1) b)
    rw [MulEquiv.symm_apply_apply] at hmono
    simp only [Finsupp.single_eq_same] at hmono
    rw [hbridge, hmono]
    congr 1
    simp
  -- Intertwining of the specialized linearization with weight summands.
  have hinter : ∀ (s : 𝟙_ (Over S) ⟶ G₁) (b : ℤ),
      (Scheme.Modules.pullback (𝟙 F.scheme)).map (D.summand b).ι ≫
          bigJFixedSpecializedNormalMap (Z := Over.mk F.over.hom) (W := Over.mk Y.over.hom) i' hC hz s =
        (Scheme.Modules.pullbackId F.scheme).hom.app (D.summand b).toSheafOfModules ≫
          (D.summand b).ι ≫
            Scheme.Modules.globalSectionsSmul Nd
              (F.over.hom.appTop
                ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
                  (((ClosedPointAction.pointsEquiv s).val) ^ b))) := by
    intro s b
    have hw := bigJFixed_weight_inclusion F.over.hom Nd L D b
    dsimp only at hw
    have hσa' : ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left ≫ (snd G₁ (Over.mk F.over.hom)).left = 𝟙 F.scheme := hz s
    have hσq : ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left ≫ (snd G₁ (Over.mk F.over.hom)).left = 𝟙 F.scheme := by
      have h : ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)) ≫
          snd G₁ (Over.mk F.over.hom) = 𝟙 (Over.mk F.over.hom) := by simp
      exact congrArg Over.Hom.left h
    have hσπ : ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left ≫ (fst G₁ (Over.mk F.over.hom)).left = F.over.hom ≫ s.left := by
      have h : ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)) ≫
          fst G₁ (Over.mk F.over.hom) =
          SemiCartesianMonoidalCategory.toUnit (Over.mk F.over.hom) ≫ s := by
        calc ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)) ≫
              fst G₁ (Over.mk F.over.hom)
            = (λ_ (Over.mk F.over.hom)).inv ≫
              ((s ▷ Over.mk F.over.hom) ≫ fst G₁ (Over.mk F.over.hom)) :=
            Category.assoc _ _ _
          _ = (λ_ (Over.mk F.over.hom)).inv ≫
              (fst (𝟙_ (Over S)) (Over.mk F.over.hom) ≫ s) := by
            rw [CartesianMonoidalCategory.whiskerRight_fst]
          _ = SemiCartesianMonoidalCategory.toUnit (Over.mk F.over.hom) ≫ s :=
            CartesianMonoidalCategory.leftUnitor_inv_fst_assoc _ _
      have h2 := congrArg Over.Hom.left h
      simp only [Over.comp_left, Over.toUnit_left] at h2
      exact h2
    have hσw : ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left.appTop ((fst G₁ (Over.mk F.over.hom)).left.appTop ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))) =
        F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
          (((ClosedPointAction.pointsEquiv s).val) ^ b)) := by
      calc ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left.appTop ((fst G₁ (Over.mk F.over.hom)).left.appTop ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1)))
          = (((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left ≫ (fst G₁ (Over.mk F.over.hom)).left).appTop ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1)) := by
            simpa using (appTop_comp_assoc ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (fst G₁ (Over.mk F.over.hom)).left (𝟙 _) _).symm
        _ = (F.over.hom ≫ s.left).appTop ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1)) := congrArg (fun f => f.appTop ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))) hσπ
        _ = F.over.hom.appTop (s.left.appTop ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))) := by
            simpa using (appTop_comp_assoc F.over.hom s.left (𝟙 _) _).symm
        _ = _ := by rw [hchar s b]
    have hcc : (Scheme.Modules.pullbackCongr hσa'.symm).hom.app (D.summand b).toSheafOfModules ≫
        (Scheme.Modules.pullbackCongr hσq).hom.app (D.summand b).toSheafOfModules = 𝟙 _ := by
      have htr : ∀ {u v w : F.scheme ⟶ F.scheme} (h1 : u = v) (h2 : v = w)
          (M : F.scheme.Modules),
          (Scheme.Modules.pullbackCongr h1).hom.app M ≫
            (Scheme.Modules.pullbackCongr h2).hom.app M =
            (Scheme.Modules.pullbackCongr (h1.trans h2)).hom.app M := by
        intro u v w h1 h2 M
        cases h1; cases h2
        rw [show Scheme.Modules.pullbackCongr (rfl : u = u) = Iso.refl _ from rfl]
        simp
      rw [htr]
      rfl
    rw [bigJFixed_normal_motion_aux]
    calc (Scheme.Modules.pullback (𝟙 F.scheme)).map (D.summand b).ι ≫
          (((Scheme.Modules.pullbackCongr hσa'.symm).hom.app Nd) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).inv.app Nd) ≫ (Scheme.Modules.pullback ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left).map L.pullbackIso.hom ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).hom.app Nd) ≫ ((Scheme.Modules.pullbackCongr hσq).hom.app Nd) ≫ ((Scheme.Modules.pullbackId F.scheme).hom.app Nd))
        = ((Scheme.Modules.pullbackCongr hσa'.symm).hom.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).inv.app (D.summand b).toSheafOfModules) ≫ (Scheme.Modules.pullback ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left).map ((Scheme.Modules.pullback (snd G₁ (Over.mk F.over.hom)).left).map (D.summand b).ι) ≫ (Scheme.Modules.pullback ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left).map L.pullbackIso.hom ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).hom.app Nd) ≫ ((Scheme.Modules.pullbackCongr hσq).hom.app Nd) ≫ ((Scheme.Modules.pullbackId F.scheme).hom.app Nd) := by
          simp only [Category.assoc, NatTrans.naturality_assoc, Functor.comp_map]
      _ = ((Scheme.Modules.pullbackCongr hσa'.symm).hom.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).inv.app (D.summand b).toSheafOfModules) ≫ (Scheme.Modules.pullback ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left).map ((Scheme.Modules.pullback (snd G₁ (Over.mk F.over.hom)).left).map (D.summand b).ι) ≫ (Scheme.Modules.globalSectionsSmul ((Scheme.Modules.pullback ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left).obj ((Scheme.Modules.pullback (snd G₁ (Over.mk F.over.hom)).left).obj Nd)) (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (((ClosedPointAction.pointsEquiv s).val) ^ b)))) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).hom.app Nd) ≫ ((Scheme.Modules.pullbackCongr hσq).hom.app Nd) ≫ ((Scheme.Modules.pullbackId F.scheme).hom.app Nd) := by
          simp only [Category.assoc, ← Functor.map_comp_assoc, hw]
          simp only [Functor.map_comp,
            AlgebraicGeometry.Scheme.Modules.pullback_map_globalSectionsSmul]
          erw [hσw]
          simp only [Category.assoc]
      _ = ((Scheme.Modules.pullbackCongr hσa'.symm).hom.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).inv.app (D.summand b).toSheafOfModules) ≫ (Scheme.Modules.pullback ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left).map ((Scheme.Modules.pullback (snd G₁ (Over.mk F.over.hom)).left).map (D.summand b).ι) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).hom.app Nd) ≫ (Scheme.Modules.globalSectionsSmul ((Scheme.Modules.pullback (((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left ≫ (snd G₁ (Over.mk F.over.hom)).left)).obj Nd) (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (((ClosedPointAction.pointsEquiv s).val) ^ b)))) ≫ ((Scheme.Modules.pullbackCongr hσq).hom.app Nd) ≫ ((Scheme.Modules.pullbackId F.scheme).hom.app Nd) := by
          simp only [Category.assoc,
            AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_naturality_assoc]
      _ = ((Scheme.Modules.pullbackCongr hσa'.symm).hom.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).inv.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).hom.app (D.summand b).toSheafOfModules) ≫ (Scheme.Modules.pullback (((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left ≫ (snd G₁ (Over.mk F.over.hom)).left)).map (D.summand b).ι ≫ (Scheme.Modules.globalSectionsSmul ((Scheme.Modules.pullback (((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left ≫ (snd G₁ (Over.mk F.over.hom)).left)).obj Nd) (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (((ClosedPointAction.pointsEquiv s).val) ^ b)))) ≫ ((Scheme.Modules.pullbackCongr hσq).hom.app Nd) ≫ ((Scheme.Modules.pullbackId F.scheme).hom.app Nd) := by
          simp only [Category.assoc, ← Functor.comp_map, NatTrans.naturality_assoc]
      _ = ((Scheme.Modules.pullbackCongr hσa'.symm).hom.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).inv.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).hom.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackCongr hσq).hom.app (D.summand b).toSheafOfModules) ≫ (Scheme.Modules.pullback (𝟙 F.scheme)).map (D.summand b).ι ≫ (Scheme.Modules.globalSectionsSmul ((Scheme.Modules.pullback (𝟙 F.scheme)).obj Nd) (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (((ClosedPointAction.pointsEquiv s).val) ^ b)))) ≫ ((Scheme.Modules.pullbackId F.scheme).hom.app Nd) := by
          simp only [Category.assoc,
            AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_naturality_assoc,
            NatTrans.naturality_assoc]
      _ = ((Scheme.Modules.pullbackCongr hσa'.symm).hom.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).inv.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).hom.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackCongr hσq).hom.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackId F.scheme).hom.app (D.summand b).toSheafOfModules) ≫ (D.summand b).ι ≫ (Scheme.Modules.globalSectionsSmul Nd (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (((ClosedPointAction.pointsEquiv s).val) ^ b)))) := by
          simp only [Category.assoc]
          rw [AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_naturality,
            ← Category.assoc ((Scheme.Modules.pullback (𝟙 F.scheme)).map (D.summand b).ι) ((Scheme.Modules.pullbackId F.scheme).hom.app Nd) (Scheme.Modules.globalSectionsSmul ((𝟭 F.scheme.Modules).obj Nd) (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (((ClosedPointAction.pointsEquiv s).val) ^ b)))),
            (Scheme.Modules.pullbackId F.scheme).hom.naturality (D.summand b).ι]
          simp only [Category.assoc, CategoryTheory.Functor.id_obj, CategoryTheory.Functor.id_map]
      _ = ((Scheme.Modules.pullbackId F.scheme).hom.app (D.summand b).toSheafOfModules) ≫ (D.summand b).ι ≫ (Scheme.Modules.globalSectionsSmul Nd (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (((ClosedPointAction.pointsEquiv s).val) ^ b)))) := by
          rw [← Category.assoc ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).inv.app (D.summand b).toSheafOfModules) ((Scheme.Modules.pullbackComp ((λ_ (Over.mk F.over.hom)).inv ≫ (s ▷ Over.mk F.over.hom)).left (snd G₁ (Over.mk F.over.hom)).left).hom.app (D.summand b).toSheafOfModules) (((Scheme.Modules.pullbackCongr hσq).hom.app (D.summand b).toSheafOfModules) ≫ ((Scheme.Modules.pullbackId F.scheme).hom.app (D.summand b).toSheafOfModules) ≫ (D.summand b).ι ≫ (Scheme.Modules.globalSectionsSmul Nd (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (((ClosedPointAction.pointsEquiv s).val) ^ b))))),
            Iso.inv_hom_id_app, Category.id_comp,
            ← Category.assoc ((Scheme.Modules.pullbackCongr hσa'.symm).hom.app (D.summand b).toSheafOfModules) ((Scheme.Modules.pullbackCongr hσq).hom.app (D.summand b).toSheafOfModules) (((Scheme.Modules.pullbackId F.scheme).hom.app (D.summand b).toSheafOfModules) ≫ (D.summand b).ι ≫ (Scheme.Modules.globalSectionsSmul Nd (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (((ClosedPointAction.pointsEquiv s).val) ^ b))))),
            hcc, Category.id_comp]
  have hz0 : Limits.IsZero (D.summand 0).toSheafOfModules := by
    have h := hzero' 0 hw
    change Limits.IsZero (D.summand (-0)).toSheafOfModules at h
    rwa [neg_zero] at h
  refine ⟨hca,hcb,?_⟩
  apply bigJFixed_conormal_epi_of_normal_iso i' hC hz t hca hcb
  refine bigJFixed_normal_diagonal F.over.hom Nd (fun b => (D.summand b).toSheafOfModules)
    (fun b => (D.summand b).ι) D.direct_sum hz0 _ _ ?_ ?_
  · intro b
    have hv : (ClosedPointAction.pointsEquiv t).val = 2 := by rw [ht]; rfl
    have h := hinter t b
    rw [hv] at h
    exact h
  · intro b
    have hη : ClosedPointAction.pointsEquiv η[(T₀).X] = 1 := map_one _
    have h := hinter η[(T₀).X] b
    simp only [hη, Units.val_one, one_zpow, map_one, Scheme.Modules.globalSectionsSmul_one,
      Category.comp_id] at h
    exact h

theorem bigJFixed_normal_motion (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) :
    ∃ t : 𝟙_ (Over S) ⟶ (T₀).X,
      let a := ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
      ∃ (ca : i.left ≫ a = 𝟙 _ ≫ i.left)
        (cb : i.left ≫ 𝟙 Y.scheme = 𝟙 _ ≫ i.left),
        let M : F.scheme.Modules := i.left.conormal.obj
        let A : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap ca
        let B : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap cb
        Epi (A - B) := by
  exact ⟨ClosedPointAction.pointsEquiv.symm (Units.mk0 (2 : ℂ) (by norm_num)),
    seidelEndMotion_qepi_two Y F i hw V hV⟩

end HodgeAtoms
