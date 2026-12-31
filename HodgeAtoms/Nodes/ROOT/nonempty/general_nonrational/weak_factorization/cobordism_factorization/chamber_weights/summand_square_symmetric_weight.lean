module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- The pullback symmetric-power comparison on the pullback of a sheafified symmetric tensor
of sections over an open is the sheafified image of that tensor under pullback of sections. -/
private theorem pullbackSymmetricPowerComparison_pullbackSections_unit_gen
    {Y X : Scheme} (g : Y ⟶ X) (d : ℕ) (N : X.Modules) (U : X.Opens)
    (x : (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (op U)).symmetricPower d) :
    ((Scheme.Modules.pullbackSymmetricPowerComparison g d).app N).val.app (op (g ⁻¹ᵁ U))
        (g.pullbackSections ((SheafOfModules.symmetricPower X.sheaf d).obj N) U
          (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
            (SheafOfModules.symmetricPowerUnit d N) (op U) x)) =
      PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
        (SheafOfModules.symmetricPowerUnit d ((Scheme.Modules.pullback g).obj N)) (op (g ⁻¹ᵁ U))
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
          ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom g.toRingCatSheafHom).app (op U)).hom
            (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (op U))
            (PresheafOfModulesOfCommRing.obj (R := Y.sheaf.obj) ((Scheme.Modules.pullback g).obj N).val
              (op (g ⁻¹ᵁ U)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U))) d x) := by
  rw [Scheme.Modules.pullbackSymmetricPowerComparison_eq]
  exact (congrArg (fun t ↦ ((SheafOfModules.pullbackSymmetricPowerComparison
      (Scheme.Modules.pullbackPushforwardAdjunction g) d).app N).val.app (op (g ⁻¹ᵁ U)) t)
    ((Scheme.Hom.pullbackSections_apply g ((SheafOfModules.symmetricPower X.sheaf d).obj N) U
      (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
        (SheafOfModules.symmetricPowerUnit d N) (op U) x)).trans
      (congrArg (fun t ↦ Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
          g).unit.app ((SheafOfModules.symmetricPower X.sheaf d).obj N)) U t)
        (SheafOfModules.symmetricPowerUnit_app (R := X.sheaf) d N (op U) x)))).trans
    ((SheafOfModules.pullbackSymmetricPowerComparison_app_val_app_unit
      (Scheme.Modules.pullbackPushforwardAdjunction g) d N (op U) x).trans
      (SheafOfModules.symmetricPowerUnit_app (R := Y.sheaf) d
        ((Scheme.Modules.pullback g).obj N) (op (g ⁻¹ᵁ U)) _).symm)

/-- Rank-one torus characters on an open add: the character of weight `b + c` is the product
of the characters of weights `b` and `c`. -/
private theorem rankOneTorusCharacterOnOpen_add_gen {R : Type} [CommRing R] {P : Scheme}
    (g : P ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) (U : P.Opens) (b c : ℤ) :
    rankOneTorusCharacterOnOpen g U (b + c) =
      rankOneTorusCharacterOnOpen g U b * rankOneTorusCharacterOnOpen g U c := by
  have hcast {S T : Scheme} (h : S = T) (x y : Γ(S, ⊤)) :
      (h ▸ x : Γ(T, ⊤)) * (h ▸ y : Γ(T, ⊤)) = h ▸ (x * y : Γ(S, ⊤)) := by
    subst h; rfl
  have hsingle : (MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (b + c))) (1 : R) :
      MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R) *
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) c)) (1 : R) := by
    rw [Finsupp.single_add, ofAdd_add, MonoidAlgebra.single_mul_single, mul_one]
  dsimp [rankOneTorusCharacterOnOpen]
  rw [hsingle, map_mul, ← hcast, map_mul, map_mul]

/-- The included section of a weight-`b` summand section satisfies the section character
equation for the linearization, with scalar the rank-one character of weight `b` pulled back
along the projection from the product with the group scheme. -/
@[blueprint "HodgeAtoms.summand_sectionCharacterEquation_gen"]
theorem summand_sectionCharacterEquation_gen {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq)
    (b : ℤ) (W : X.AffineZariskiSite)
    (t : Γ((Wd.summand b).toSheafOfModules, W.toOpens)) :
    sectionCharacterEquation
      ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
      E _ L.pullbackIso.hom (𝟙 _) W.toOpens
      (((G[R] ⊗ Over.mk p).left).presheaf.map
        ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).leTop.op)
        (((Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
          (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b)))
      (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t) := by
  obtain ⟨ρ, κ, hκ1, hκ2, hκ3, -⟩ := Wd.on_affines
  letI : X.Over (S[R]) := ⟨p⟩
  letI : Module R Γ(E, W.toOpens) :=
    letI : Module Γ(X, W.toOpens) (E.val.obj (Opposite.op W.toOpens)) :=
      (E.val.obj (Opposite.op W.toOpens)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (Opposite.op W.toOpens)).hom
  letI : Module R ((fun U : {U : X.Opens // IsAffineOpen U} =>
      E.val.obj (Opposite.op U.1)) ⟨W.toOpens, W.property⟩) :=
    letI : Module Γ(X, W.toOpens) (E.val.obj (Opposite.op W.toOpens)) :=
      (E.val.obj (Opposite.op W.toOpens)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (Opposite.op W.toOpens)).hom
  haveI : TauCeti.Comodule R (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))
      Γ(E, W.toOpens) := ρ ⟨W.toOpens, W.property⟩
  have hs_mem : Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t ∈
      TauCeti.DiagonalizableGroup.weightSpace
        ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (Opposite.op U.1))
          ⟨W.toOpens, W.property⟩)
        (CoalgHom.id R (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) := by
    have hmem : Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t ∈
        Set.range (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens) := ⟨t, rfl⟩
    rw [hκ3 b ⟨W.toOpens, W.property⟩] at hmem
    exact hmem
  have hcoact : (ρ ⟨W.toOpens, W.property⟩).coact
        (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t) =
      Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t ⊗ₜ[R]
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R) :
          MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) := by
    have h := (@TauCeti.DiagonalizableGroup.mem_weightSpace R _
      (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))) _ _ _ _
      ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (Opposite.op U.1))
        ⟨W.toOpens, W.property⟩)
      _ _ _ (CoalgHom.id R (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))
      (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b))
      (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)).mp hs_mem
    simp at h
    exact h
  have hL : L.pullbackIso.hom.app
        (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens)
        (((Scheme.Modules.pullbackCongr haq).inv.app E).app
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens)
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E W.toOpens
            (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)))
      = (((G[R] ⊗ Over.mk p).left).presheaf.map
            ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).leTop.op)
            ((show ((G[R] ⊗ Over.mk p).left ⟶ (G[R]).left) from
                (Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
              ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
                  (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
                (Scheme.ΓSpecIso (CommRingCat.of
                  (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
                  (MonoidAlgebra.single
                    (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R))))) •
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E W.toOpens
            (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)) := by
    have step1 : L.pullbackIso.hom.app
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens)
          (((Scheme.Modules.pullbackCongr haq).inv.app E).app
            (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens)
            (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E W.toOpens
              (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)))
        = κ ⟨W.toOpens, W.property⟩
            ((ρ ⟨W.toOpens, W.property⟩).coact
              (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)) :=
      (hκ2 ⟨W.toOpens, W.property⟩ _).symm
    have step2 : κ ⟨W.toOpens, W.property⟩
          ((ρ ⟨W.toOpens, W.property⟩).coact
            (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)) =
        κ ⟨W.toOpens, W.property⟩ (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t ⊗ₜ[R]
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R) :
            MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) :=
      congrArg (κ ⟨W.toOpens, W.property⟩) hcoact
    have step3 : κ ⟨W.toOpens, W.property⟩
          (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t ⊗ₜ[R]
            (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R) :
              MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))) =
        (((G[R] ⊗ Over.mk p).left).presheaf.map
              ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).leTop.op)
              ((show ((G[R] ⊗ Over.mk p).left ⟶ (G[R]).left) from
                  (Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
                ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
                    (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
                  (Scheme.ΓSpecIso (CommRingCat.of
                    (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
                    (MonoidAlgebra.single
                      (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R))))) •
            (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E W.toOpens
              (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)) :=
      hκ1 ⟨W.toOpens, W.property⟩ _ _
    exact step1.trans (step2.trans step3)
  have hχ : rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b =
      ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (1 : R))) := by
    simp only [rankOneTorusCharacterOnOpen]
    rw [show (TopologicalSpace.Opens.leTop (⊤ : (G[R]).left.Opens)).op = 𝟙 (op ⊤) from
      Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    simp
  have hle : ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens ≤
      ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) ⁻¹ᵁ W.toOpens := by
    rw [haq]
  refine ⟨hle, ?_⟩
  have hcong := Scheme.Hom.pullbackSectionsLE_congr
    (g := (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))
    (g' := (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) haq
    (M := E) (U := W.toOpens)
    (V := ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens) (hV := hle)
    (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)
  have hcong' : (((Scheme.Modules.pullbackCongr haq).hom.app E).app
        (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens))
        ((((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))).pullbackSectionsLE
          E W.toOpens _ hle
          (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t))) =
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E W.toOpens
        (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t) :=
    hcong.trans (Scheme.Hom.pullbackSectionsLE_self _ _ _ _)
  have happ : ∀ {Y : Scheme} {M N K : Y.Modules} {U : Y.Opens} (φ : M ⟶ N) (ψ : N ⟶ K)
      (x : Γ(M, U)), Scheme.Modules.Hom.app (φ ≫ ψ) U x =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U x) := by
    intro Y M N K U φ ψ x
    simp only [Scheme.Modules.Hom.app_apply]
    rfl
  have hLE : ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))).pullbackSectionsLE
        E W.toOpens _ hle (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t) =
      (((Scheme.Modules.pullbackCongr haq).inv.app E).app
        (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens))
        (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E W.toOpens
          (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)) := by
    calc ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))).pullbackSectionsLE
          E W.toOpens _ hle (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)
        = Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr haq).inv.app E) _
            (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr haq).hom.app E) _
              (((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))).pullbackSectionsLE
                E W.toOpens _ hle
                (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t))) := by
          rw [← happ ((Scheme.Modules.pullbackCongr haq).hom.app E)
            ((Scheme.Modules.pullbackCongr haq).inv.app E), Iso.hom_inv_id_app]
          rfl
      _ = (((Scheme.Modules.pullbackCongr haq).inv.app E).app
            (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens))
            (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E W.toOpens
              (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)) :=
          congrArg _ hcong'
  rw [hLE, hχ]
  exact hL

universe u

/-- On sections, the symmetric power of a morphism of presheaves of modules is the induced
map of symmetric algebras. -/
private theorem coe_symmetricPower_map_app_val_gen {C : Type u} [Category.{u} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{u}} (n : ℕ) {M N : PresheafOfModulesOfCommRing.{u} R}
    (φ : M ⟶ N) (U : Cᵒᵖ)
    (y : (PresheafOfModulesOfCommRing.obj M U).symmetricPower n) :
    Subtype.val (PresheafOfModules.Hom.app'
        ((PresheafOfModulesOfCommRing.symmetricPower n).map φ) U y) =
      SymmetricAlgebra.mapₛₗ (PresheafOfModules.Hom.app' φ U).hom y.val := by
  rw [PresheafOfModules.Hom.app', PresheafOfModulesOfCommRing.symmetricPower_map_app]
  exact ModuleCat.symmetricPower.coe_map_apply_eq_mapₛₗ _ n y

/-- The square of a weight-`b` summand section satisfies the degree-two symmetric-power
character equation for the original linearization, with scalar the square of the rank-one
character of weight `b`. -/
private theorem summand_square_symmetricPowerCharacterEquation_gen {R : Type} [CommRing R]
    {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq)
    (b : ℤ) (W : X.AffineZariskiSite)
    (t : Γ((Wd.summand b).toSheafOfModules, W.toOpens)) :
    symmetricPowerCharacterEquation
      ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
      E L.pullbackIso.hom W.toOpens 2
      ((((G[R] ⊗ Over.mk p).left).presheaf.map
        ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).leTop.op)
        (((Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
          (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b))) *
      (((G[R] ⊗ Over.mk p).left).presheaf.map
        ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.toOpens).leTop.op)
        (((Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
          (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b))))
      ((E.symmetricPowerSectionsIso W.property 2).hom
          ⟨SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
              (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t) *
            SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
              (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t), by
            have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
              Γ(X, W.toOpens) Γ(E, W.toOpens) (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)
            simp only [pow_one] at h1
            simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
            exact Submodule.mul_mem_mul h1 h1⟩) := by
  set a : (G[R] ⊗ Over.mk p).left ⟶ X :=
    (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) with ha
  set q : (G[R] ⊗ Over.mk p).left ⟶ X :=
    (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) with hq
  set s : Γ(E, W.toOpens) :=
    Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t with hs
  set c : Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens) :=
    ((G[R] ⊗ Over.mk p).left).presheaf.map (q ⁻¹ᵁ W.toOpens).leTop.op
      (((Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
        (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b)) with hc
  set x : (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) E.val
      (op W.toOpens)).symmetricPower 2 :=
    ⟨SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) s *
      SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) s, by
      have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
        Γ(X, W.toOpens) Γ(E, W.toOpens) s
      simp only [pow_one] at h1
      simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
      exact Submodule.mul_mem_mul h1 h1⟩ with hx
  set σ : Γ((SheafOfModules.symmetricPower X.sheaf 2).obj E, W.toOpens) :=
    (E.symmetricPowerSectionsIso W.property 2).hom x with hσdef
  have hle : q ⁻¹ᵁ W.toOpens ≤ a ⁻¹ᵁ W.toOpens := by rw [haq]
  have hT1 := summand_sectionCharacterEquation_gen p E L haq Wd b W t
  obtain ⟨hT1le, hT1eq⟩ := hT1
  have hσ : σ = PresheafOfModules.Hom.app' (R := X.sheaf.obj)
      (SheafOfModules.symmetricPowerUnit 2 E) (op W.toOpens) x := by
    rw [hσdef, Scheme.Modules.symmetricPowerSectionsIso_hom_apply]
    show (SheafOfModules.symmetricPowerIso 2 E).inv.val.app (op W.toOpens)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
            ((PresheafOfModulesOfCommRing.symmetricPower (R := X.sheaf.obj) 2).obj
              E.val)).app (op W.toOpens) x) = _
    exact (SheafOfModules.symmetricPowerUnit_app (R := X.sheaf) 2 E (op W.toOpens) x).symm
  refine ⟨hle, ?_⟩
  show ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E ≫
        (SheafOfModules.symmetricPower ((G[R] ⊗ Over.mk p).left).sheaf 2).map
          L.pullbackIso.hom).app (q ⁻¹ᵁ W.toOpens)
        (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E)
          W.toOpens (q ⁻¹ᵁ W.toOpens) hle σ) =
      (c * c) • ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app
        (q ⁻¹ᵁ W.toOpens)
        (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W.toOpens σ)
  have hLHS : ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E ≫
        (SheafOfModules.symmetricPower ((G[R] ⊗ Over.mk p).left).sheaf 2).map
          L.pullbackIso.hom).app (q ⁻¹ᵁ W.toOpens)
        (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E)
          W.toOpens (q ⁻¹ᵁ W.toOpens) hle σ) =
      PresheafOfModules.Hom.app' (R := ((G[R] ⊗ Over.mk p).left).sheaf.obj)
        (SheafOfModules.symmetricPowerUnit 2 ((Scheme.Modules.pullback q).obj E))
        (op (q ⁻¹ᵁ W.toOpens))
        ⟨SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
            Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
              (c • q.pullbackSections E W.toOpens s) *
          SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
            Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
              (c • q.pullbackSections E W.toOpens s), by
          have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
            Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
            Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
            (c • q.pullbackSections E W.toOpens s)
          simp only [pow_one] at h1
          simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
          exact Submodule.mul_mem_mul h1 h1⟩ := by
    have hnatgen : ∀ {Y : Scheme} (d : ℕ) {M N : Y.Modules} (φ : M ⟶ N) (U : Y.Opens)
        (y : (PresheafOfModulesOfCommRing.obj (R := Y.sheaf.obj) M.val (op U)).symmetricPower d),
        ((SheafOfModules.symmetricPower Y.sheaf d).map φ).val.app (op U)
            (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
              (SheafOfModules.symmetricPowerUnit d M) (op U) y) =
          PresheafOfModules.Hom.app' (R := Y.sheaf.obj) (SheafOfModules.symmetricPowerUnit d N) (op U)
            (PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
              ((PresheafOfModulesOfCommRing.symmetricPower d).map φ.val) (op U) y) := by
      intro Y d M N φ U y
      have hnat := SheafOfModules.symmetricPowerUnit_naturality (R := Y.sheaf) d φ
      have h := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.app (op U)) hnat) y
      simp only [PresheafOfModules.Hom.app', PresheafOfModules.comp_app] at h ⊢
      exact h.symm
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.app_apply, Scheme.Modules.Hom.app_apply,
      Scheme.Hom.pullbackSectionsLE_apply, PresheafOfModules.naturality_apply,
      hσ, pullbackSymmetricPowerComparison_pullbackSections_unit_gen,
      PresheafOfModules.naturality_apply,
      hnatgen,
      ← PresheafOfModules.naturality_apply]
    have hfac : (((Scheme.Modules.pullback q).obj E).val.map (homOfLE hle).op)
          ((L.pullbackIso.hom.val.app (op (a ⁻¹ᵁ W.toOpens)))
            (a.pullbackSections E W.toOpens s)) =
        c • q.pullbackSections E W.toOpens s := by
      have hnat := ConcreteCategory.congr_hom
        (L.pullbackIso.hom.val.naturality (homOfLE hle).op)
        (a.pullbackSections E W.toOpens s)
      have hnat2 : (ConcreteCategory.hom (L.pullbackIso.hom.val.app (op (q ⁻¹ᵁ W.toOpens))))
            ((ConcreteCategory.hom (((Scheme.Modules.pullback a).obj E).val.map (homOfLE hle).op))
              (a.pullbackSections E W.toOpens s)) =
          (ConcreteCategory.hom (((Scheme.Modules.pullback q).obj E).val.map (homOfLE hle).op))
            ((ConcreteCategory.hom (L.pullbackIso.hom.val.app (op (a ⁻¹ᵁ W.toOpens))))
              (a.pullbackSections E W.toOpens s)) := hnat
      rw [← hnat2]
      erw [← Scheme.Hom.pullbackSectionsLE_apply]
      exact hT1eq
    have hunit : ((ModuleCat.semilinearMapAddEquiv
          ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app
            (op W.toOpens)).hom
          (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) E.val (op W.toOpens))
          (PresheafOfModulesOfCommRing.obj (R := ((G[R] ⊗ Over.mk p).left).sheaf.obj)
            ((Scheme.Modules.pullback a).obj E).val (op (a ⁻¹ᵁ W.toOpens)))).symm
        (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app E).val.app
          (op W.toOpens))) s =
      a.pullbackSections E W.toOpens s := by
      exact (ModuleCat.semilinearMapAddEquiv_symm_apply_apply _ _ _ _ s).trans
        (Scheme.Hom.pullbackSections_apply a E W.toOpens s).symm
    congr 1
    apply Subtype.ext
    erw [PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply,
      coe_symmetricPower_map_app_val_gen,
      TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply, hx, Subtype.coe_mk,
      map_mul, SymmetricAlgebra.mapₛₗ_ι, map_mul,
      SymmetricAlgebra.mapₛₗ_ι, map_mul, SymmetricAlgebra.mapₛₗ_ι]
    congr 1 <;>
      (erw [ModuleCat.semilinearMapAddEquiv_symm_apply_apply,
        ModuleCat.semilinearMapAddEquiv_symm_apply_apply];
       rw [hunit];
       exact congrArg _ hfac)
  have hRHS : ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app
        (q ⁻¹ᵁ W.toOpens)
        (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W.toOpens σ) =
      PresheafOfModules.Hom.app' (R := ((G[R] ⊗ Over.mk p).left).sheaf.obj)
        (SheafOfModules.symmetricPowerUnit 2 ((Scheme.Modules.pullback q).obj E))
        (op (q ⁻¹ᵁ W.toOpens))
        ⟨SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
            Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
              (q.pullbackSections E W.toOpens s) *
          SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
            Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
              (q.pullbackSections E W.toOpens s), by
          have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
            Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
            Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
            (q.pullbackSections E W.toOpens s)
          simp only [pow_one] at h1
          simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
          exact Submodule.mul_mem_mul h1 h1⟩ := by
    rw [hσ]
    simp only [Scheme.Modules.Hom.app_apply]
    rw [pullbackSymmetricPowerComparison_pullbackSections_unit_gen]
    congr 1
    apply Subtype.ext
    erw [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply, hx, Subtype.coe_mk,
      map_mul, SymmetricAlgebra.mapₛₗ_ι]
    congr 1 <;>
      (erw [ModuleCat.semilinearMapAddEquiv_symm_apply_apply];
       exact congrArg _ (Scheme.Hom.pullbackSections_apply q E W.toOpens s).symm)
  rw [hLHS, hRHS]
  have hten : (⟨SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
          (c • q.pullbackSections E W.toOpens s) *
      SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
          (c • q.pullbackSections E W.toOpens s), by
      have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
        Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
        (c • q.pullbackSections E W.toOpens s)
      simp only [pow_one] at h1
      simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
      exact Submodule.mul_mem_mul h1 h1⟩ :
      (PresheafOfModulesOfCommRing.obj (R := ((G[R] ⊗ Over.mk p).left).sheaf.obj)
        ((Scheme.Modules.pullback q).obj E).val (op (q ⁻¹ᵁ W.toOpens))).symmetricPower 2) =
    (c * c) • ⟨SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
          (q.pullbackSections E W.toOpens s) *
      SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
          (q.pullbackSections E W.toOpens s), by
      have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
        Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
        Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
        (q.pullbackSections E W.toOpens s)
      simp only [pow_one] at h1
      simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
      exact Submodule.mul_mem_mul h1 h1⟩ := by
    apply Subtype.ext
    change SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
          Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
          (c • q.pullbackSections E W.toOpens s) *
        SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
          Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
          (c • q.pullbackSections E W.toOpens s) =
        (c * c) • (SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
          Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
          (q.pullbackSections E W.toOpens s) *
        SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
          Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
          (q.pullbackSections E W.toOpens s))
    rw [show SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
          Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
          (c • q.pullbackSections E W.toOpens s) =
        c • SymmetricAlgebra.ι Γ(((G[R] ⊗ Over.mk p).left), q ⁻¹ᵁ W.toOpens)
          Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W.toOpens)
          (q.pullbackSections E W.toOpens s) from _root_.map_smul _ _ _,
      Algebra.smul_def, Algebra.smul_def, map_mul]
    ring
  rw [hten]
  exact _root_.map_smul (PresheafOfModules.Hom.app' (R := ((G[R] ⊗ Over.mk p).left).sheaf.obj)
    (SheafOfModules.symmetricPowerUnit 2 ((Scheme.Modules.pullback q).obj E))
    (op (q ⁻¹ᵁ W.toOpens))).hom (c * c) _

/-- Transport of the degree-one action equation along the first symmetric power
identification, left-hand side: applying the degree-one identification to the action side
of the symmetric square equation gives the inverse pullback comparison applied to the
nested symmetric square action. -/
private theorem sym2TransportLHS_gen {P X : Scheme} (a q : P ⟶ X) (E : X.Modules)
    (Lh : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E)
    (L2h : (Scheme.Modules.pullback a).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E) ⟶
      (Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))
    (hL2 : L2h = ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) ≫
      (SheafOfModules.symmetricPower P.sheaf 2).map Lh ≫ inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E))
    (W : X.Opens) (hle : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W)
    (σ : Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W)) :
    Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) (q ⁻¹ᵁ W)
      ((((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ (SheafOfModules.symmetricPower P.sheaf 1).map L2h).app (q ⁻¹ᵁ W)
        (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (q ⁻¹ᵁ W) hle (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ))) =
    Scheme.Modules.Hom.app (inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)) (q ⁻¹ᵁ W)
      (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPower P.sheaf 2).map Lh) (q ⁻¹ᵁ W)
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W (q ⁻¹ᵁ W) hle σ))) := by
  have happ : ∀ {Y : Scheme} {M N K : Y.Modules} {U : Y.Opens} (φ : M ⟶ N) (ψ : N ⟶ K)
      (x : Γ(M, U)), Scheme.Modules.Hom.app (φ ≫ ψ) U x =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U x) := by
    intro Y M N K U φ ψ x
    simp only [Scheme.Modules.Hom.app_apply]
    rfl
  have happ_id : ∀ {Y : Scheme} {M : Y.Modules} {U : Y.Opens} (x : Γ(M, U)),
      Scheme.Modules.Hom.app (𝟙 M) U x = x := by
    intro Y M U x
    simp
  have hmorph : (((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ (SheafOfModules.symmetricPower P.sheaf 1).map L2h) ≫ ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) =
      (Scheme.Modules.pullback a).map ((SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ L2h := by
    calc (((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ (SheafOfModules.symmetricPower P.sheaf 1).map L2h) ≫ ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)))
        = ((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ ((SheafOfModules.symmetricPower P.sheaf 1).map L2h ≫ ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)))) :=
          CategoryTheory.Category.assoc _ _ _
      _ = ((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ ((((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app
              ((Scheme.Modules.pullback a).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) ≫ L2h)) :=
          congrArg _ ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.naturality L2h)
      _ = (((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app
              ((Scheme.Modules.pullback a).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)))) ≫ L2h :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = (Scheme.Modules.pullback a).map ((SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ L2h :=
          congrArg (· ≫ L2h)
            (Scheme.Modules.pullbackSymmetricPowerComparison_app_comp_symmetricPowerOneIso
              a ((SheafOfModules.symmetricPower X.sheaf 2).obj E))
  have hinner : Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ) = σ := by
    exact (happ _ _ σ).symm.trans
      ((congrArg (fun φ => Scheme.Modules.Hom.app φ W σ)
        (Iso.inv_hom_id_app (SheafOfModules.symmetricPowerOneIso X.sheaf)
          ((SheafOfModules.symmetricPower X.sheaf 2).obj E))).trans (happ_id σ))
  calc Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) (q ⁻¹ᵁ W)
        ((((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ (SheafOfModules.symmetricPower P.sheaf 1).map L2h).app (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (q ⁻¹ᵁ W) hle (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ)))
      = Scheme.Modules.Hom.app ((((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫
            (SheafOfModules.symmetricPower P.sheaf 1).map L2h) ≫ ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)))) (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (q ⁻¹ᵁ W) hle (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ)) := (happ _ _ _).symm
    _ = Scheme.Modules.Hom.app ((Scheme.Modules.pullback a).map ((SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ L2h) (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (q ⁻¹ᵁ W) hle (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ)) :=
        congrArg (fun φ => Scheme.Modules.Hom.app φ (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (q ⁻¹ᵁ W) hle (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ))) hmorph
    _ = Scheme.Modules.Hom.app L2h (q ⁻¹ᵁ W)
          (Scheme.Modules.Hom.app ((Scheme.Modules.pullback a).map ((SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) (q ⁻¹ᵁ W)
            (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (q ⁻¹ᵁ W) hle (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ))) := happ _ _ _
    _ = Scheme.Modules.Hom.app L2h (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W (q ⁻¹ᵁ W) hle
            (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ))) :=
        congrArg _ (Scheme.Hom.pullbackSectionsLE_naturality a ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (q ⁻¹ᵁ W) hle
          ((SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ))
    _ = Scheme.Modules.Hom.app L2h (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W (q ⁻¹ᵁ W) hle σ) :=
        congrArg (fun z => Scheme.Modules.Hom.app L2h (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W (q ⁻¹ᵁ W) hle z)) hinner
    _ = Scheme.Modules.Hom.app (inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)) (q ⁻¹ᵁ W)
          (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPower P.sheaf 2).map Lh) (q ⁻¹ᵁ W)
            (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) (q ⁻¹ᵁ W)
              (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W (q ⁻¹ᵁ W) hle σ))) := by
        rw [hL2]
        exact (happ (((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) ≫ (SheafOfModules.symmetricPower P.sheaf 2).map Lh)
            (inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)) _).trans
          (congrArg _ (happ ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E)
            ((SheafOfModules.symmetricPower P.sheaf 2).map Lh) _))

/-- Transport of the degree-one action equation along the first symmetric power
identification, right-hand side: applying the degree-one identification to the scalar
multiple of the projection side gives the same scalar multiple of the pulled-back
section of the symmetric square. -/
private theorem sym2TransportRHS_gen {P X : Scheme} (a q : P ⟶ X) (E : X.Modules)
    (W : X.Opens) (σ : Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W)) (c2 : Γ(P, q ⁻¹ᵁ W)) :
    Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) (q ⁻¹ᵁ W)
      (c2 • ((Scheme.Modules.pullbackSymmetricPowerComparison q 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)).app (q ⁻¹ᵁ W)
        (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ))) =
    c2 • q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W σ := by
  have happ : ∀ {Y : Scheme} {M N K : Y.Modules} {U : Y.Opens} (φ : M ⟶ N) (ψ : N ⟶ K)
      (x : Γ(M, U)), Scheme.Modules.Hom.app (φ ≫ ψ) U x =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U x) := by
    intro Y M N K U φ ψ x
    simp only [Scheme.Modules.Hom.app_apply]
    rfl
  have happ_id : ∀ {Y : Scheme} {M : Y.Modules} {U : Y.Opens} (x : Γ(M, U)),
      Scheme.Modules.Hom.app (𝟙 M) U x = x := by
    intro Y M U x
    simp
  have hinner : Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ) = σ := by
    exact (happ _ _ σ).symm.trans
      ((congrArg (fun φ => Scheme.Modules.Hom.app φ W σ)
        (Iso.inv_hom_id_app (SheafOfModules.symmetricPowerOneIso X.sheaf)
          ((SheafOfModules.symmetricPower X.sheaf 2).obj E))).trans (happ_id σ))
  exact ((Scheme.Modules.Hom.app_smul _ _ _).trans
    (congrArg (fun z : Γ(((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)), q ⁻¹ᵁ W) => c2 • z) (happ _ _ _).symm)).trans
    ((congrArg (fun z : Γ(((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)), q ⁻¹ᵁ W) => c2 • z)
      (congrArg (fun φ => Scheme.Modules.Hom.app φ (q ⁻¹ᵁ W)
          (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ)))
        (Scheme.Modules.pullbackSymmetricPowerComparison_app_comp_symmetricPowerOneIso
          q ((SheafOfModules.symmetricPower X.sheaf 2).obj E)))).trans
    ((congrArg (fun z : Γ(((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)), q ⁻¹ᵁ W) => c2 • z)
      (Scheme.Hom.pullbackSections_naturality q ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W ((SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ))).trans
    (congrArg (fun z : Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W) => c2 • q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W z) hinner)))

/-- The degree-one section corresponding to a section of the second symmetric power
satisfies the degree-one symmetric-power character equation whenever the section
satisfies the degree-two equation for the square of the scalar. -/
private theorem sym2SectionCharacterEquation_gen {P X : Scheme} (a q : P ⟶ X) (E : X.Modules)
    (Lh : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E)
    (L2h : (Scheme.Modules.pullback a).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E) ⟶
      (Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))
    (hL2 : L2h = ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) ≫
      (SheafOfModules.symmetricPower P.sheaf 2).map Lh ≫ inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E))
    (W : X.Opens) (hle : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W)
    (σ : Γ(((SheafOfModules.symmetricPower X.sheaf 2).obj E), W)) (c2 c : Γ(P, q ⁻¹ᵁ W)) (hc2 : c2 = c * c)
    (h6 : (((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) ≫ (SheafOfModules.symmetricPower P.sheaf 2).map Lh).app (q ⁻¹ᵁ W)
        (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W (q ⁻¹ᵁ W) hle σ) =
      (c * c) • ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app (q ⁻¹ᵁ W) (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W σ)) :
    sectionCharacterEquation a q _ _
      (((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ (SheafOfModules.symmetricPower P.sheaf 1).map L2h) ((Scheme.Modules.pullbackSymmetricPowerComparison q 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E))
      W c2 (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ) := by
  have happ : ∀ {Y : Scheme} {M N K : Y.Modules} {U : Y.Opens} (φ : M ⟶ N) (ψ : N ⟶ K)
      (x : Γ(M, U)), Scheme.Modules.Hom.app (φ ≫ ψ) U x =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U x) := by
    intro Y M N K U φ ψ x
    simp only [Scheme.Modules.Hom.app_apply]
    rfl
  have happ_id : ∀ {Y : Scheme} {M : Y.Modules} {U : Y.Opens} (x : Γ(M, U)),
      Scheme.Modules.Hom.app (𝟙 M) U x = x := by
    intro Y M U x
    simp
  refine ⟨hle, ?_⟩
  have hinj : Function.Injective
      (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) (q ⁻¹ᵁ W)) := by
    apply Function.LeftInverse.injective
      (g := Scheme.Modules.Hom.app
        ((SheafOfModules.symmetricPowerOneIso P.sheaf).inv.app
          ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) (q ⁻¹ᵁ W))
    intro x
    calc Scheme.Modules.Hom.app
          ((SheafOfModules.symmetricPowerOneIso P.sheaf).inv.app
            ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) (q ⁻¹ᵁ W)
          (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) (q ⁻¹ᵁ W) x)
        = Scheme.Modules.Hom.app (((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) ≫
            ((SheafOfModules.symmetricPowerOneIso P.sheaf).inv.app
              ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)))) (q ⁻¹ᵁ W) x := (happ _ _ x).symm
      _ = Scheme.Modules.Hom.app (𝟙 _) (q ⁻¹ᵁ W) x :=
          congrArg (fun φ => Scheme.Modules.Hom.app φ (q ⁻¹ᵁ W) x)
            (Iso.hom_inv_id_app _ _)
      _ = x := happ_id x
  apply hinj
  have hH6nest : Scheme.Modules.Hom.app
        ((SheafOfModules.symmetricPower P.sheaf 2).map Lh) (q ⁻¹ᵁ W)
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W (q ⁻¹ᵁ W) hle σ)) =
      (c * c) • ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app (q ⁻¹ᵁ W) (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W σ) :=
    (happ _ _ _).symm.trans h6
  calc Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) (q ⁻¹ᵁ W)
        ((((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) ≫ (SheafOfModules.symmetricPower P.sheaf 1).map L2h).app (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (q ⁻¹ᵁ W) hle (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ)))
      = Scheme.Modules.Hom.app (inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)) (q ⁻¹ᵁ W)
          (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPower P.sheaf 2).map Lh)
            (q ⁻¹ᵁ W)
            (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) (q ⁻¹ᵁ W)
              (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W (q ⁻¹ᵁ W) hle σ))) :=
        sym2TransportLHS_gen a q E Lh L2h hL2 W hle σ
    _ = (c * c) • q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W σ := by
        calc Scheme.Modules.Hom.app (inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)) (q ⁻¹ᵁ W)
              (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPower P.sheaf 2).map Lh)
                (q ⁻¹ᵁ W)
                (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) (q ⁻¹ᵁ W)
                  (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W (q ⁻¹ᵁ W) hle σ)))
            = Scheme.Modules.Hom.app (inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)) (q ⁻¹ᵁ W)
                ((c * c) • ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app (q ⁻¹ᵁ W) (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W σ)) :=
              congrArg _ hH6nest
          _ = (c * c) • Scheme.Modules.Hom.app (inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)) (q ⁻¹ᵁ W)
                (((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app (q ⁻¹ᵁ W) (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W σ)) :=
              Scheme.Modules.Hom.app_smul _ _ _
          _ = (c * c) • Scheme.Modules.Hom.app (((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E) ≫ inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)) (q ⁻¹ᵁ W)
                (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W σ) := congrArg (fun z : Γ(((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)), q ⁻¹ᵁ W) => (c * c) • z) (happ _ _ _).symm
          _ = (c * c) • q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W σ :=
              congrArg (fun z : Γ(((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)), q ⁻¹ᵁ W) => (c * c) • z) ((congrArg (fun φ => Scheme.Modules.Hom.app φ (q ⁻¹ᵁ W)
                  (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W σ)) (IsIso.hom_inv_id _)).trans (happ_id _))
    _ = Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso P.sheaf).hom.app ((Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E))) (q ⁻¹ᵁ W)
          (c2 • ((Scheme.Modules.pullbackSymmetricPowerComparison q 1).app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)).app (q ⁻¹ᵁ W) (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 1).obj ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app ((SheafOfModules.symmetricPower X.sheaf 2).obj E)) W σ))) :=
        (congrArg (· • q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W σ) hc2).symm.trans
          (sym2TransportRHS_gen a q E W σ c2).symm

/-- The square of a weight-`b` summand section has symmetric coordinate weight `2 * b` for the
induced linearization of `Sym² E`: the degree-one section of `Sym (Sym² E)` corresponding to
the square of the included section in `Sym² E` over an affine open satisfies the character
equation for the rank-one torus character `2 * b`. -/
@[blueprint "summand_square_symmetric_weight"]
theorem summandSquare_symmetricWeight {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    [SheafOfModules.IsCoherent
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (b : ℤ) (W : X.AffineZariskiSite)
    (t : Γ((Wd.summand b).toSheafOfModules, W.toOpens)) :
    let D₂ : QuasicoherentSheaf X :=
      ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj E, inferInstance⟩
    ∃ (σ : Γ((SheafOfModules.symmetricPower X.sheaf 2).obj E, W.toOpens))
      (u : Γ(((gradedSymmetricAlgebra X).obj D₂).obj.X 1, W.toOpens)),
      σ = (E.symmetricPowerSectionsIso W.property 2).hom
          ⟨SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
              (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t) *
            SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
              (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t), by
            have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
              Γ(X, W.toOpens) Γ(E, W.toOpens) (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t)
            simp only [pow_one] at h1
            simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
            exact Submodule.mul_mem_mul h1 h1⟩ ∧
      u = (gradedSymmetricAlgebraXOneIso D₂).inv.app W.toOpens σ ∧
      u ∈ symmetricCoordinateWeight p D₂ (sym2Linearization p E L) W.toOpens 1
        (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ (2 * b)) := by
  intro D₂
  set a : (G[R] ⊗ Over.mk p).left ⟶ X :=
    (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) with ha
  set q : (G[R] ⊗ Over.mk p).left ⟶ X :=
    (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) with hq
  set gf : (G[R] ⊗ Over.mk p).left ⟶ (G[R]).left :=
    (Over.forget (S[R])).map (fst (G[R]) (Over.mk p)) with hgf
  set s : Γ(E, W.toOpens) :=
    Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t with hs
  set χb : Γ((G[R]).left, ⊤) :=
    rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b with hχb
  set χ2 : Γ((G[R]).left, ⊤) :=
    rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ (2 * b) with hχ2
  set c : Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens) :=
    ((G[R] ⊗ Over.mk p).left).presheaf.map (q ⁻¹ᵁ W.toOpens).leTop.op
      (gf.appTop χb) with hc
  set c2 : Γ((G[R] ⊗ Over.mk p).left, q ⁻¹ᵁ W.toOpens) :=
    ((G[R] ⊗ Over.mk p).left).presheaf.map (q ⁻¹ᵁ W.toOpens).leTop.op
      (gf.appTop χ2) with hc2
  have hle : q ⁻¹ᵁ W.toOpens ≤ a ⁻¹ᵁ W.toOpens := by rw [haq]
  set σ : Γ((SheafOfModules.symmetricPower X.sheaf 2).obj E, W.toOpens) :=
    (E.symmetricPowerSectionsIso W.property 2).hom
      ⟨SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) s *
        SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens) s, by
        have h1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
          Γ(X, W.toOpens) Γ(E, W.toOpens) s
        simp only [pow_one] at h1
        simp only [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_two]
        exact Submodule.mul_mem_mul h1 h1⟩ with hσdef
  set u : Γ(((gradedSymmetricAlgebra X).obj D₂).obj.X 1, W.toOpens) :=
    (gradedSymmetricAlgebraXOneIso D₂).inv.app W.toOpens σ with hu
  refine ⟨σ, u, rfl, rfl, ?_⟩
  have happ : ∀ {Y : Scheme} {M N K : Y.Modules} {U : Y.Opens} (φ : M ⟶ N) (ψ : N ⟶ K)
      (x : Γ(M, U)), Scheme.Modules.Hom.app (φ ≫ ψ) U x =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U x) := by
    intro Y M N K U φ ψ x
    simp only [Scheme.Modules.Hom.app_apply]
    rfl
  have hc2eq : c2 = c * c := by
    rw [hc2, hc, hχ2, hχb, show 2 * b = b + b from two_mul b,
      rankOneTorusCharacterOnOpen_add_gen, map_mul, map_mul]
  have hσ1 : (eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D₂ 1)).app
        W.toOpens u =
      Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app D₂.obj)
        W.toOpens σ := by
    rw [hu, gradedSymmetricAlgebraXOneIso_inv]
    calc Scheme.Modules.Hom.app
          (eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D₂ 1))
          W.toOpens
          (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app D₂.obj ≫
              eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D₂ 1).symm)
            W.toOpens σ)
        = Scheme.Modules.Hom.app
            (((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app D₂.obj ≫
                eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D₂ 1).symm) ≫
              eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D₂ 1))
            W.toOpens σ := (happ _ _ σ).symm
      _ = Scheme.Modules.Hom.app
            ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app D₂.obj ≫
              eqToHom ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D₂ 1).symm.trans
                (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D₂ 1)))
            W.toOpens σ :=
          congrArg (fun φ => Scheme.Modules.Hom.app φ W.toOpens σ)
            ((CategoryTheory.Category.assoc _ _ _).trans (congrArg _ (eqToHom_trans _ _)))
      _ = Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app D₂.obj)
            W.toOpens σ :=
          (congrArg (fun φ => Scheme.Modules.Hom.app
              ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app D₂.obj ≫ φ) W.toOpens σ)
            (eqToHom_refl _ _)).trans
            (congrArg (fun φ => Scheme.Modules.Hom.app φ W.toOpens σ)
              (CategoryTheory.Category.comp_id _))
  set σ1 : Γ((SheafOfModules.symmetricPower X.sheaf 1).obj D₂.obj, W.toOpens) :=
    (eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D₂ 1)).app
      W.toOpens u with hσ1def
  have hσ1eq : σ1 =
      Scheme.Modules.Hom.app ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app D₂.obj)
        W.toOpens σ := hσ1
  have hL2 : (sym2Linearization p E L).pullbackIso.hom =
      (Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E ≫
        (SheafOfModules.symmetricPower ((G[R] ⊗ Over.mk p).left).sheaf 2).map
          L.pullbackIso.hom ≫
        inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E) :=
    congrArg Iso.hom (sym2Linearization_pullbackIso p E L)
  have hH6 := summand_square_symmetricPowerCharacterEquation_gen p E L haq Wd b W t
  obtain ⟨hH6le, hH6eq⟩ := hH6
  have hH6eq2 : ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E ≫
        (SheafOfModules.symmetricPower ((G[R] ⊗ Over.mk p).left).sheaf 2).map
          L.pullbackIso.hom).app (q ⁻¹ᵁ W.toOpens)
        (a.pullbackSectionsLE ((SheafOfModules.symmetricPower X.sheaf 2).obj E)
          W.toOpens (q ⁻¹ᵁ W.toOpens) hle σ) =
      (c * c) • ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app
        (q ⁻¹ᵁ W.toOpens)
        (q.pullbackSections ((SheafOfModules.symmetricPower X.sheaf 2).obj E) W.toOpens σ) :=
    hH6eq
  change sectionCharacterEquation a q _ _
    ((Scheme.Modules.pullbackSymmetricPowerComparison a 1).app D₂.obj ≫
      (SheafOfModules.symmetricPower ((G[R] ⊗ Over.mk p).left).sheaf 1).map
        (sym2Linearization p E L).pullbackIso.hom)
    ((Scheme.Modules.pullbackSymmetricPowerComparison q 1).app D₂.obj)
    W.toOpens c2 σ1
  refine ⟨hle, ?_⟩
  rw [hσ1eq]
  exact (sym2SectionCharacterEquation_gen a q E L.pullbackIso.hom
    (sym2Linearization p E L).pullbackIso.hom hL2 W.toOpens hle σ c2 c hc2eq hH6eq2).2

end HodgeAtoms
