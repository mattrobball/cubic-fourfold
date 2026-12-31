module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.symmetric_power_pullback_aux
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.RelativeProj.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.AlgebraicGeometry.Morphisms.Affine

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

set_option linter.style.haveILetI false in
/-- For each rank-cut index `j`, the minus twist `a j - 1` lies in the
coordinate chamber's set of twists. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.intermediate_maps_minus_mem"]
theorem intermediateMapsMinusMem
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a)
    (j : Fin m) :
    let C := D.nativeCompactification
    letI := C.actionVbar
    letI := C.actionX₂
    let e : splitTorusOver 𝐒 (Fin 1) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin 1) :=
      splitTorusOverSpecIso ℂ (Fin 1)
    let eX : (splitTorusOver 𝐒 (Fin 1)).X ≅ 𝐆 := (Grp.forget _).mapIso e
    letI : IsMonHom eX.hom := (inferInstance : IsMonHom e.hom.hom.hom)
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
      Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
      Mod.scalarRestriction eX.hom (Over.mk x₂)
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let D₀ : QuasicoherentSheaf X₂ := ⟨C.E, inferInstance⟩
    let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E
    let D₂ : QuasicoherentSheaf X₂ := ⟨E₂, inferInstance⟩
    letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
    letI : SheafOfModules.IsCoherent
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
      AlgebraicGeometry.Scheme.isCoherent_unit X₂
    let i₂ : C.compactification.Xbar ⟶ Scheme.Modules.projectiveBundle (D₂.obj : X₂.Modules) :=
      C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀
    let i : C.compactification.Xbar ⟶ ((gradedSymmetricAlgebra X₂).obj D₂).obj.relativeProj :=
      i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom
    haveI : IsClosedImmersion C.projectiveEmbedding.left :=
      C.projectiveEmbedding_closedImmersion
    haveI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
      quadraticVeroneseMap_isClosedImmersion D₀
    haveI : IsClosedImmersion i₂ :=
      inferInstanceAs (IsClosedImmersion
        (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
    haveI : IsClosedImmersion i :=
      inferInstanceAs (IsClosedImmersion
        (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
    a j - 1 ∈ c.1.2.chamber.twists :=
  let C := D.nativeCompactification
  letI := C.actionVbar
  letI := C.actionX₂
  let e : splitTorusOver 𝐒 (Fin 1) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin 1) :=
    splitTorusOverSpecIso ℂ (Fin 1)
  let eX : (splitTorusOver 𝐒 (Fin 1)).X ≅ 𝐆 := (Grp.forget _).mapIso e
  letI : IsMonHom eX.hom := (inferInstance : IsMonHom e.hom.hom.hom)
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
    Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
  letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
    Mod.scalarRestriction eX.hom (Over.mk x₂)
  letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  let D₀ : QuasicoherentSheaf X₂ := ⟨C.E, inferInstance⟩
  let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E
  let D₂ : QuasicoherentSheaf X₂ := ⟨E₂, inferInstance⟩
  letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
  letI : SheafOfModules.IsCoherent
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
    AlgebraicGeometry.Scheme.isCoherent_unit X₂
  let i₂ : C.compactification.Xbar ⟶ Scheme.Modules.projectiveBundle (D₂.obj : X₂.Modules) :=
    C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀
  let i : C.compactification.Xbar ⟶ ((gradedSymmetricAlgebra X₂).obj D₂).obj.relativeProj :=
    i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom
  letI : IsClosedImmersion C.projectiveEmbedding.left :=
    C.projectiveEmbedding_closedImmersion
  letI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
    quadraticVeroneseMap_isClosedImmersion D₀
  letI : IsClosedImmersion i₂ :=
    inferInstanceAs (IsClosedImmersion
      (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
  letI : IsClosedImmersion i :=
    inferInstanceAs (IsClosedImmersion
      (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
  (c.1.2.selectedTwists).symm ▸ ⟨j, Or.inl rfl⟩

/-- The rank-one torus character of weight zero is the unit section of the structure sheaf. -/
@[blueprint "rank_one_torus_character_on_open_zero"]
theorem rankOneTorusCharacterOnOpen_zero {R : Type} [CommRing R] {P : Scheme}
    (g : P ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) (U : P.Opens) :
    rankOneTorusCharacterOnOpen g U 0 = 1 := by
  dsimp [rankOneTorusCharacterOnOpen]
  set H := MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))
  have hsingle :
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (0 : ℤ))) (1 : R) :
        H) = 1 := by
    rw [Finsupp.single_zero, ofAdd_zero, ← MonoidAlgebra.one_def]
  have hcast {S T : Scheme} (h : S = T) : (h ▸ (1 : Γ(S, ⊤)) : Γ(T, ⊤)) = 1 := by
    subst h; rfl
  rw [hsingle, map_one, hcast, map_one, map_one]

/-- The unit homogeneous section of a linearized graded symmetric algebra has rank-one
character weight zero, on an open whose projection inverse image lies in its action inverse
image. -/
@[blueprint "symmetric_coordinate_weight_one_mem"]
theorem symmetricCoordinateWeight_one_mem_rankOne {R : Type} [CommRing R] {Y : Scheme}
    (y : Y ⟶ Spec (CommRingCat.of R))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk y)]
    (D : QuasicoherentSheaf Y)
    (L : CoherentLinearizationGeneral (G := Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1)))
      y D.obj)
    (W : Y.Opens)
    (hWle : ((Over.forget (Spec (CommRingCat.of R))).map
        (snd (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk y))) ⁻¹ᵁ W ≤
      ((Over.forget (Spec (CommRingCat.of R))).map
        (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (X := Over.mk y))) ⁻¹ᵁ
          W) :
    GradedMonoid.GOne.one (A := fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W)) ∈
      symmetricCoordinateWeight y D L W 0
        (rankOneTorusCharacterOnOpen (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
          ⊤ 0) := by
  set G : Over (Spec (CommRingCat.of R)) :=
    Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
  set P : Scheme := (G ⊗ Over.mk y).left
  set a : P ⟶ Y := (Over.forget (Spec (CommRingCat.of R))).map (ModObj.smul (M := G) (X := Over.mk y))
  set q : P ⟶ Y := (Over.forget (Spec (CommRingCat.of R))).map (snd G (Over.mk y))
  set gf : P ⟶ G.left := (Over.forget (Spec (CommRingCat.of R))).map (fst G (Over.mk y))
  set χ : Γ(G.left, ⊤) := rankOneTorusCharacterOnOpen (𝟙 G.left) ⊤ 0
  set c : Γ(P, q ⁻¹ᵁ W) := P.presheaf.map (q ⁻¹ᵁ W).leTop.op (Scheme.Hom.appTop gf χ)
  set A := ((gradedSymmetricAlgebra Y).obj D).obj
  set one : Γ(A.X 0, W) := GradedMonoid.GOne.one (A := fun n ↦ Γ(A.X n, W))
  set s0 : Γ((SheafOfModules.symmetricPower Y.sheaf 0).obj D.obj, W) :=
    (eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D 0)).app W one
  set Liso : (Scheme.Modules.pullback a).obj D.obj ≅ (Scheme.Modules.pullback q).obj D.obj :=
    L.pullbackIso
  set f :
      (Scheme.Modules.pullback a).obj ((SheafOfModules.symmetricPower Y.sheaf 0).obj D.obj) ⟶
        (SheafOfModules.symmetricPower P.sheaf 0).obj ((Scheme.Modules.pullback q).obj D.obj) :=
    (Scheme.Modules.pullbackSymmetricPowerComparison a 0).app D.obj ≫
      (SheafOfModules.symmetricPower P.sheaf 0).map Liso.hom
  set gcmp :
      (Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower Y.sheaf 0).obj D.obj) ⟶
        (SheafOfModules.symmetricPower P.sheaf 0).obj ((Scheme.Modules.pullback q).obj D.obj) :=
    (Scheme.Modules.pullbackSymmetricPowerComparison q 0).app D.obj
  change sectionCharacterEquation a q _ _ f gcmp W c s0
  refine ⟨hWle, ?_⟩
  have hc : c = 1 := by
    dsimp [c, χ]
    rw [rankOneTorusCharacterOnOpen_zero, map_one, map_one]
  have hs0 :
      s0 =
        Scheme.Modules.Hom.app
          ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).inv.app D.obj) W
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor W) (1 : Γ(Y, W))) := by
    dsimp [s0, one]
    rw [CategoryTheory.CommMon.sections_gOne_def A W,
      TauCeti.AlgebraicGeometry.one_gradedSymmetricAlgebra D]
    set ε1 := Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor W) (1 : Γ(Y, W))
    set zinv := (SheafOfModules.symmetricPowerZeroIso Y.sheaf).inv.app D.obj
    set e := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D 0
    change Scheme.Modules.Hom.app (eqToHom e) W
        (Scheme.Modules.Hom.app (zinv ≫ eqToHom e.symm) W ε1) =
      Scheme.Modules.Hom.app zinv W ε1
    have happ_comp {M N K : Y.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) (x : Γ(M, W)) :
        Scheme.Modules.Hom.app (φ ≫ ψ) W x =
          Scheme.Modules.Hom.app ψ W (Scheme.Modules.Hom.app φ W x) := by
      simp only [Scheme.Modules.Hom.app_apply]
      rfl
    rw [happ_comp (φ := zinv) (ψ := eqToHom e.symm) (x := ε1)]
    exact Scheme.Modules.eqToHom_app_eqToHom_symm_app e W
      (Scheme.Modules.Hom.app zinv W ε1)
  have hL :
      f.app (q ⁻¹ᵁ W) (a.pullbackSectionsLE _ W (q ⁻¹ᵁ W) hWle s0) =
        gcmp.app (q ⁻¹ᵁ W) (q.pullbackSections _ W s0) := by
    rw [hs0]
    set ε1 := Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor W) (1 : Γ(Y, W))
    set zY := (SheafOfModules.symmetricPowerZeroIso Y.sheaf).inv.app D.obj
    set hP := (SheafOfModules.symmetricPowerZeroIso P.sheaf).hom.app
      ((Scheme.Modules.pullback q).obj D.obj)
    set invP := (SheafOfModules.symmetricPowerZeroIso P.sheaf).inv.app
      ((Scheme.Modules.pullback q).obj D.obj)
    set εP :=
      Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)) (1 : Γ(P, q ⁻¹ᵁ W))
    have happ {X : Scheme} {M N K : X.Modules} {U : X.Opens}
        (φ : M ⟶ N) (ψ : N ⟶ K) (x : Γ(M, U)) :
        Scheme.Modules.Hom.app (φ ≫ ψ) U x =
          Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U x) := by
      simp only [Scheme.Modules.Hom.app_apply]; rfl
    have hidP : ∀ x : Γ((SheafOfModules.symmetricPower P.sheaf 0).obj
          ((Scheme.Modules.pullback q).obj D.obj), q ⁻¹ᵁ W),
        Scheme.Modules.Hom.app invP (q ⁻¹ᵁ W) (Scheme.Modules.Hom.app hP (q ⁻¹ᵁ W) x) =
          x := by
      intro x
      rw [← happ hP invP x]
      exact (congrArg (fun ψ => Scheme.Modules.Hom.app ψ (q ⁻¹ᵁ W) x)
        (Iso.hom_inv_id_app (SheafOfModules.symmetricPowerZeroIso P.sheaf)
          ((Scheme.Modules.pullback q).obj D.obj))).trans (Eq.refl _)
    have hcancel {x y : Γ((SheafOfModules.symmetricPower P.sheaf 0).obj
          ((Scheme.Modules.pullback q).obj D.obj), q ⁻¹ᵁ W)}
        (h : Scheme.Modules.Hom.app hP (q ⁻¹ᵁ W) x =
          Scheme.Modules.Hom.app hP (q ⁻¹ᵁ W) y) : x = y := by
      have hx := congrArg (fun t => Scheme.Modules.Hom.app invP (q ⁻¹ᵁ W) t) h
      rwa [hidP, hidP] at hx
    have hRHShom :
        Scheme.Modules.Hom.app hP (q ⁻¹ᵁ W)
            (gcmp.app (q ⁻¹ᵁ W)
              (q.pullbackSections _ W (Scheme.Modules.Hom.app zY W ε1))) =
          εP := by
      have hnat :
          q.pullbackSections _ W (Scheme.Modules.Hom.app zY W ε1) =
            ((Scheme.Modules.pullback q).map zY).app (q ⁻¹ᵁ W)
              (q.pullbackSections (𝟙_ Y.Modules) W ε1) :=
        (Scheme.Hom.pullbackSections_naturality (g := q) (M := 𝟙_ Y.Modules) (U := W)
          (f := zY) ε1).symm
      have hid :
          ((Scheme.Modules.pullback q).map
              ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj)).app (q ⁻¹ᵁ W)
            (((Scheme.Modules.pullback q).map zY).app (q ⁻¹ᵁ W)
              (q.pullbackSections (𝟙_ Y.Modules) W ε1)) =
            q.pullbackSections (𝟙_ Y.Modules) W ε1 := by
        calc Scheme.Modules.Hom.app
              ((Scheme.Modules.pullback q).map
                ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj)) (q ⁻¹ᵁ W)
              (Scheme.Modules.Hom.app ((Scheme.Modules.pullback q).map zY) (q ⁻¹ᵁ W)
                (q.pullbackSections (𝟙_ Y.Modules) W ε1))
            = Scheme.Modules.Hom.app
                ((Scheme.Modules.pullback q).map
                  (zY ≫ (SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj))
                (q ⁻¹ᵁ W) (q.pullbackSections (𝟙_ Y.Modules) W ε1) :=
              (happ _ _ _).symm.trans (congrArg
                (fun ψ => Scheme.Modules.Hom.app ψ (q ⁻¹ᵁ W)
                  (q.pullbackSections (𝟙_ Y.Modules) W ε1))
                (Functor.map_comp _ _ _).symm)
          _ = Scheme.Modules.Hom.app
                ((Scheme.Modules.pullback q).map (𝟙 _)) (q ⁻¹ᵁ W)
                (q.pullbackSections (𝟙_ Y.Modules) W ε1) :=
              congrArg
                (fun ψ => Scheme.Modules.Hom.app ((Scheme.Modules.pullback q).map ψ)
                  (q ⁻¹ᵁ W) (q.pullbackSections (𝟙_ Y.Modules) W ε1))
                (Iso.inv_hom_id_app _ _)
          _ = q.pullbackSections (𝟙_ Y.Modules) W ε1 := by simp
      rw [hnat]
      refine Eq.trans (b := Scheme.Modules.Hom.app
          ((Scheme.Modules.pullback q).map
              ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj) ≫
            SheafOfModules.pullbackObjUnitToUnit q.toRingCatSheafHom) (q ⁻¹ᵁ W)
          (((Scheme.Modules.pullback q).map zY).app (q ⁻¹ᵁ W)
            (q.pullbackSections (𝟙_ Y.Modules) W ε1))) ?_ ?_
      · rw [← happ gcmp hP,
          Scheme.Modules.pullbackSymmetricPowerComparison_app_comp_symmetricPowerZeroIso
            (f := q) D.obj]
      refine Eq.trans (b := Scheme.Modules.Hom.app
          (SheafOfModules.pullbackObjUnitToUnit q.toRingCatSheafHom) (q ⁻¹ᵁ W)
          (Scheme.Modules.Hom.app
            ((Scheme.Modules.pullback q).map
              ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj)) (q ⁻¹ᵁ W)
            (Scheme.Modules.Hom.app ((Scheme.Modules.pullback q).map zY) (q ⁻¹ᵁ W)
              (q.pullbackSections (𝟙_ Y.Modules) W ε1)))) ?_ ?_
      · exact happ _ _ _
      refine Eq.trans (b := Scheme.Modules.Hom.app
          (SheafOfModules.pullbackObjUnitToUnit q.toRingCatSheafHom) (q ⁻¹ᵁ W)
          (q.pullbackSections (𝟙_ Y.Modules) W ε1)) ?_ ?_
      · rw [hid]
      refine Eq.trans (b := Scheme.Modules.Hom.app
          (Scheme.Modules.pullbackObjUnitIso q).hom (q ⁻¹ᵁ W)
          (q.pullbackSections (𝟙_ Y.Modules) W ε1)) ?_ ?_
      · exact congrArg
          (fun ψ => Scheme.Modules.Hom.app ψ (q ⁻¹ᵁ W)
            (q.pullbackSections (𝟙_ Y.Modules) W ε1))
          (Scheme.Modules.pullbackObjUnitIso_hom q).symm
      refine Eq.trans (b := Functor.LaxMonoidal.ε
          (Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)) (q.app W (1 : Γ(Y, W)))) ?_ ?_
      · exact Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε (g := q) (U := W)
          (1 : Γ(Y, W))
      · simp [εP, Scheme.Modules.sectionsFunctor_ε, map_one]
    have hLHShom :
        Scheme.Modules.Hom.app hP (q ⁻¹ᵁ W)
            (f.app (q ⁻¹ᵁ W)
              (a.pullbackSectionsLE _ W (q ⁻¹ᵁ W) hWle
                (Scheme.Modules.Hom.app zY W ε1))) =
          εP := by
      have hnat :
          a.pullbackSections _ W (Scheme.Modules.Hom.app zY W ε1) =
            ((Scheme.Modules.pullback a).map zY).app (a ⁻¹ᵁ W)
              (a.pullbackSections (𝟙_ Y.Modules) W ε1) :=
        (Scheme.Hom.pullbackSections_naturality (g := a) (M := 𝟙_ Y.Modules) (U := W)
          (f := zY) ε1).symm
      have hid :
          ((Scheme.Modules.pullback a).map
              ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj)).app (a ⁻¹ᵁ W)
            (((Scheme.Modules.pullback a).map zY).app (a ⁻¹ᵁ W)
              (a.pullbackSections (𝟙_ Y.Modules) W ε1)) =
            a.pullbackSections (𝟙_ Y.Modules) W ε1 := by
        calc Scheme.Modules.Hom.app
              ((Scheme.Modules.pullback a).map
                ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj)) (a ⁻¹ᵁ W)
              (Scheme.Modules.Hom.app ((Scheme.Modules.pullback a).map zY) (a ⁻¹ᵁ W)
                (a.pullbackSections (𝟙_ Y.Modules) W ε1))
            = Scheme.Modules.Hom.app
                ((Scheme.Modules.pullback a).map
                  (zY ≫ (SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj))
                (a ⁻¹ᵁ W) (a.pullbackSections (𝟙_ Y.Modules) W ε1) :=
              (happ _ _ _).symm.trans (congrArg
                (fun ψ => Scheme.Modules.Hom.app ψ (a ⁻¹ᵁ W)
                  (a.pullbackSections (𝟙_ Y.Modules) W ε1))
                (Functor.map_comp _ _ _).symm)
          _ = Scheme.Modules.Hom.app
                ((Scheme.Modules.pullback a).map (𝟙 _)) (a ⁻¹ᵁ W)
                (a.pullbackSections (𝟙_ Y.Modules) W ε1) :=
              congrArg
                (fun ψ => Scheme.Modules.Hom.app ((Scheme.Modules.pullback a).map ψ)
                  (a ⁻¹ᵁ W) (a.pullbackSections (𝟙_ Y.Modules) W ε1))
                (Iso.inv_hom_id_app _ _)
          _ = a.pullbackSections (𝟙_ Y.Modules) W ε1 := by simp
      have hnatSym :
          (SheafOfModules.symmetricPower P.sheaf 0).map Liso.hom ≫
              (SheafOfModules.symmetricPowerZeroIso P.sheaf).hom.app
                ((Scheme.Modules.pullback q).obj D.obj) =
            (SheafOfModules.symmetricPowerZeroIso P.sheaf).hom.app
              ((Scheme.Modules.pullback a).obj D.obj) := by
        have h := (SheafOfModules.symmetricPowerZeroIso P.sheaf).hom.naturality Liso.hom
        have hconst :
            ((CategoryTheory.Functor.const _).obj
                (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf P.sheaf))).map
              Liso.hom =
            𝟙 _ := CategoryTheory.Functor.const_obj_map _ _ _
        exact h.trans ((congrArg
          (fun ψ => (SheafOfModules.symmetricPowerZeroIso P.sheaf).hom.app
            ((Scheme.Modules.pullback a).obj D.obj) ≫ ψ) hconst).trans (Category.comp_id _))
      have hfhP : f ≫ hP =
          (Scheme.Modules.pullback a).map
              ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj) ≫
            SheafOfModules.pullbackObjUnitToUnit a.toRingCatSheafHom := by
        calc f ≫ hP =
              ((Scheme.Modules.pullbackSymmetricPowerComparison a 0).app D.obj ≫
                  (SheafOfModules.symmetricPower P.sheaf 0).map Liso.hom) ≫
                (SheafOfModules.symmetricPowerZeroIso P.sheaf).hom.app
                  ((Scheme.Modules.pullback q).obj D.obj) := rfl
          _ = (Scheme.Modules.pullbackSymmetricPowerComparison a 0).app D.obj ≫
                ((SheafOfModules.symmetricPower P.sheaf 0).map Liso.hom ≫
                  (SheafOfModules.symmetricPowerZeroIso P.sheaf).hom.app
                    ((Scheme.Modules.pullback q).obj D.obj)) := Category.assoc _ _ _
          _ = (Scheme.Modules.pullbackSymmetricPowerComparison a 0).app D.obj ≫
                (SheafOfModules.symmetricPowerZeroIso P.sheaf).hom.app
                  ((Scheme.Modules.pullback a).obj D.obj) :=
              congrArg
                (fun ψ => (Scheme.Modules.pullbackSymmetricPowerComparison a 0).app D.obj ≫ ψ)
                hnatSym
          _ = (Scheme.Modules.pullback a).map
                ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj) ≫
              SheafOfModules.pullbackObjUnitToUnit a.toRingCatSheafHom :=
            Scheme.Modules.pullbackSymmetricPowerComparison_app_comp_symmetricPowerZeroIso
              (f := a) D.obj
      refine Eq.trans (b := Scheme.Modules.Hom.app hP (q ⁻¹ᵁ W)
          (Scheme.Modules.Hom.app f (q ⁻¹ᵁ W)
            (((Scheme.Modules.pullback a).obj
                ((SheafOfModules.symmetricPower Y.sheaf 0).obj D.obj)).presheaf.map
              (CategoryTheory.homOfLE hWle).op
              (a.pullbackSections _ W (Scheme.Modules.Hom.app zY W ε1))))) ?_ ?_
      · exact congrArg
          (fun t => Scheme.Modules.Hom.app hP (q ⁻¹ᵁ W)
            (Scheme.Modules.Hom.app f (q ⁻¹ᵁ W) t))
          (Scheme.Hom.pullbackSectionsLE_apply a _ W (q ⁻¹ᵁ W) hWle _)
      refine Eq.trans (b := Scheme.Modules.Hom.app (f ≫ hP) (q ⁻¹ᵁ W)
          (((Scheme.Modules.pullback a).obj
              ((SheafOfModules.symmetricPower Y.sheaf 0).obj D.obj)).presheaf.map
            (CategoryTheory.homOfLE hWle).op
            (a.pullbackSections _ W (Scheme.Modules.Hom.app zY W ε1)))) ?_ ?_
      · exact (happ f hP _).symm
      refine Eq.trans (b := Scheme.Modules.Hom.app
          ((Scheme.Modules.pullback a).map
              ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj) ≫
            SheafOfModules.pullbackObjUnitToUnit a.toRingCatSheafHom) (q ⁻¹ᵁ W)
          (((Scheme.Modules.pullback a).obj
              ((SheafOfModules.symmetricPower Y.sheaf 0).obj D.obj)).presheaf.map
            (CategoryTheory.homOfLE hWle).op
            (a.pullbackSections _ W (Scheme.Modules.Hom.app zY W ε1)))) ?_ ?_
      · rw [hfhP]
      refine Eq.trans (b := Scheme.Modules.Hom.app
          (SheafOfModules.pullbackObjUnitToUnit a.toRingCatSheafHom) (q ⁻¹ᵁ W)
          (Scheme.Modules.Hom.app
            ((Scheme.Modules.pullback a).map
              ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app D.obj)) (q ⁻¹ᵁ W)
            (((Scheme.Modules.pullback a).obj
                ((SheafOfModules.symmetricPower Y.sheaf 0).obj D.obj)).presheaf.map
              (CategoryTheory.homOfLE hWle).op
              (a.pullbackSections _ W (Scheme.Modules.Hom.app zY W ε1))))) ?_ ?_
      · exact happ _ _ _
      refine Eq.trans (b := Scheme.Modules.Hom.app
          (SheafOfModules.pullbackObjUnitToUnit a.toRingCatSheafHom) (q ⁻¹ᵁ W)
          (((Scheme.Modules.pullback a).obj (𝟙_ Y.Modules)).presheaf.map
            (CategoryTheory.homOfLE hWle).op
            (a.pullbackSections (𝟙_ Y.Modules) W ε1))) ?_ ?_
      · rw [Scheme.Modules.Hom.naturality_apply, hnat, hid]
        exact Eq.refl _
      refine Eq.trans (b := ((𝟙_ P.Modules).presheaf).map
          (CategoryTheory.homOfLE hWle).op
          (Scheme.Modules.Hom.app
            (SheafOfModules.pullbackObjUnitToUnit a.toRingCatSheafHom) (a ⁻¹ᵁ W)
            (a.pullbackSections (𝟙_ Y.Modules) W ε1))) ?_ ?_
      · exact Scheme.Modules.Hom.naturality_apply _ _ _
      refine Eq.trans (b := ((𝟙_ P.Modules).presheaf).map
          (CategoryTheory.homOfLE hWle).op
          (Scheme.Modules.Hom.app (Scheme.Modules.pullbackObjUnitIso a).hom (a ⁻¹ᵁ W)
            (a.pullbackSections (𝟙_ Y.Modules) W ε1))) ?_ ?_
      · exact congrArg
          (fun ψ => ((𝟙_ P.Modules).presheaf).map (CategoryTheory.homOfLE hWle).op
            (Scheme.Modules.Hom.app ψ (a ⁻¹ᵁ W)
              (a.pullbackSections (𝟙_ Y.Modules) W ε1)))
          (Scheme.Modules.pullbackObjUnitIso_hom a).symm
      refine Eq.trans (b := ((𝟙_ P.Modules).presheaf).map
          (CategoryTheory.homOfLE hWle).op
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (a ⁻¹ᵁ W))
            (a.app W (1 : Γ(Y, W))))) ?_ ?_
      · exact congrArg
          (fun s => ((𝟙_ P.Modules).presheaf).map (CategoryTheory.homOfLE hWle).op s)
          (Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε (g := a) (U := W)
            (1 : Γ(Y, W)))
      · have e1 : P.presheaf.map (CategoryTheory.homOfLE hWle).op
            (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (a ⁻¹ᵁ W))
              (a.app W (1 : Γ(Y, W)))) = (1 : Γ(P, q ⁻¹ᵁ W)) := by
          have hε : Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (a ⁻¹ᵁ W))
              (a.app W (1 : Γ(Y, W))) = (1 : Γ(P, a ⁻¹ᵁ W)) := by
            rw [Scheme.Modules.sectionsFunctor_ε]
            exact (ModuleCat.id_apply _ _).trans (map_one _)
          rw [hε]
          exact map_one _
        have e2 : εP = (1 : Γ(P, q ⁻¹ᵁ W)) := by
          show Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W))
              (1 : Γ(P, q ⁻¹ᵁ W)) = (1 : Γ(P, q ⁻¹ᵁ W))
          rw [Scheme.Modules.sectionsFunctor_ε]
          exact ModuleCat.id_apply _ _
        exact e1.trans e2.symm
    exact hcancel (hLHShom.trans hRHShom.symm)
  rw [hc, one_smul]
  exact hL

/-- Auxiliary computation for `symmetricCoordinateWeight_mul_mem_rankOne`: the product in the
graded symmetric algebra of sections, read in the symmetric algebra of the sections module,
is the product of the corresponding symmetric algebra elements. -/
private theorem gradedSymmetricSections_val_mul_aux {Y : Scheme}
    (D : QuasicoherentSheaf Y) (W : Y.Opens) (hW : AlgebraicGeometry.IsAffineOpen W)
    {d e : ℕ} {s : Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, W)}
    {t : Γ(((gradedSymmetricAlgebra Y).obj D).obj.X e, W)}
    (sx : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val
      (op W)).symmetricPower d)
    (sy : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val
      (op W)).symmetricPower e)
    (xp : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val
      (op W)).symmetricPower (d + e))
    (hx : PresheafOfModules.Hom.app' (R := Y.presheaf)
        (SheafOfModules.symmetricPowerUnit d D.obj) (op W) sx =
      ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D d)).app W) s)
    (hy : PresheafOfModules.Hom.app' (R := Y.presheaf)
        (SheafOfModules.symmetricPowerUnit e D.obj) (op W) sy =
      ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D e)).app W) t)
    (hxp : PresheafOfModules.Hom.app' (R := Y.presheaf)
        (SheafOfModules.symmetricPowerUnit (d + e) D.obj) (op W) xp =
      ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
          D (d + e))).app W)
        (GradedMonoid.GMul.mul (A := fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W))
          s t)) :
    xp.val = sx.val * sy.val := by
  have hunit_eq : ∀ {X : Scheme} (M : X.Modules) [SheafOfModules.IsQuasicoherent M]
      (U : X.Opens) (hU : AlgebraicGeometry.IsAffineOpen U) (n : ℕ)
      (z : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).symmetricPower n),
      PresheafOfModules.Hom.app' (R := X.presheaf) (SheafOfModules.symmetricPowerUnit n M)
          (op U) z =
        (Scheme.Modules.symmetricPowerSectionsIso M hU n).hom z := by
    intro X M _ U hU n z
    exact (SheafOfModules.symmetricPowerUnit_app (R := X.sheaf) n M (op U) z).trans
      (Scheme.Modules.symmetricPowerSectionsIso_hom_apply M hU n z).symm
  letI : MonoidalCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) :=
    TauCeti.SheafOfModules.monoidalCategory Y.sheaf
  letI : (PresheafOfModules.sheafification
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
  letI : CommRing ↑((Y.presheaf ⋙ forget₂ CommRingCat RingCat).obj (Opposite.op W)) :=
    inferInstanceAs (CommRing Γ(Y, W))
  letI : CommRing ↑((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj.obj (Opposite.op W)) :=
    inferInstanceAs (CommRing Γ(Y, W))
  set z : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val
      (op W)).symmetricPower (d + e) :=
    ModuleCat.symmetricPower.mul _ d e (sx ⊗ₜ[Γ(Y, W)] sy) with hzdef
  have hzval : z.val = sx.val * sy.val :=
    ModuleCat.symmetricPower.coe_mul_tmul _ sx sy
  have happ {X : Scheme} {M N K : X.Modules} {U : X.Opens}
      (φ : M ⟶ N) (ψ : N ⟶ K) (u : Γ(M, U)) :
      Scheme.Modules.Hom.app (φ ≫ ψ) U u =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U u) := by
    simp only [Scheme.Modules.Hom.app_apply]; rfl
  have hμ (W' : Y.Opens) (A B : Y.Modules) :
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W') A B =
        (Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget Y.ringCatSheaf) A B).app
          (Opposite.op W') := by
    let F : Y.Modules ⥤ PresheafOfModulesOfCommRing Y.presheaf :=
      _root_.SheafOfModules.forget _
    letI : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal Y.sheaf
    change Functor.LaxMonoidal.μ
        (F ⋙ TauCeti.PresheafOfModulesOfCommRing.evaluation (Opposite.op W')) A B = _
    rw [Functor.LaxMonoidal.comp_μ, TauCeti.PresheafOfModulesOfCommRing.evaluation_μ]
    exact Category.id_comp _
  have hμtensor {M N M' N' : Y.Modules} (φ : M ⟶ M') (ψ : N ⟶ N')
      (u : Γ(M, W)) (v : Γ(N, W)) :
      ((φ ⊗ₘ ψ).app W)
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) M N
            (u ⊗ₜ[Γ(Y, W)] v)) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) M' N'
          ((φ.app W u) ⊗ₜ[Γ(Y, W)] (ψ.app W v)) := by
    let F : Y.Modules ⥤ PresheafOfModulesOfCommRing Y.presheaf :=
      _root_.SheafOfModules.forget _
    letI : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal Y.sheaf
    have hnat := ConcreteCategory.congr_hom
      (congrArg (fun ψ : (F.obj M ⊗ F.obj N) ⟶ F.obj (M' ⊗ N') => ψ.app (Opposite.op W)) (Functor.LaxMonoidal.μ_natural F φ ψ))
      (u ⊗ₜ[Γ(Y, W)] v)
    rw [hμ W M' N', hμ W M N]
    change (F.map (φ ⊗ₘ ψ)).app (Opposite.op W)
        ((Functor.LaxMonoidal.μ F M N).app (Opposite.op W) (u ⊗ₜ[Γ(Y, W)] v)) = _
    exact hnat.symm.trans (congrArg
      (fun w => (Functor.LaxMonoidal.μ F M' N').app (Opposite.op W) w)
      (ModuleCat.MonoidalCategory.tensorHom_tmul ((F.map φ).app (Opposite.op W))
        ((F.map ψ).app (Opposite.op W)) u v))
  have hGMul : ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
          D (d + e))).app W)
        (GradedMonoid.GMul.mul (A := fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W))
          s t) =
      Scheme.Modules.Hom.app (SheafOfModules.symmetricPowerMul D.obj d e) W
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W)
          ((SheafOfModules.symmetricPower Y.sheaf d).obj D.obj)
          ((SheafOfModules.symmetricPower Y.sheaf e).obj D.obj)
          (((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D d)).app W s) ⊗ₜ[Γ(Y, W)]
            ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D e)).app W t))) := by
    calc ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
            D (d + e))).app W)
          (GradedMonoid.GMul.mul (A := fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W))
            s t)
        = ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
              D (d + e))).app W)
            (Scheme.Modules.Hom.app
              ((eqToHom (by simp only [TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X]) :
                  (((gradedSymmetricAlgebra Y).obj D).obj.X d ⊗
                      ((gradedSymmetricAlgebra Y).obj D).obj.X e) ⟶
                    (((SheafOfModules.symmetricPower Y.sheaf d).obj D.obj) ⊗
                      ((SheafOfModules.symmetricPower Y.sheaf e).obj D.obj))) ≫
                SheafOfModules.symmetricPowerMul D.obj d e ≫
                eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
                  D (d + e)).symm) W
              (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) _ _
                (s ⊗ₜ[Γ(Y, W)] t))) := by
          rw [CategoryTheory.CommMon.sections_gMul_def,
            TauCeti.AlgebraicGeometry.mul_gradedSymmetricAlgebra]
          rfl
      _ = Scheme.Modules.Hom.app (SheafOfModules.symmetricPowerMul D.obj d e) W
            (Scheme.Modules.Hom.app
              ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D d)) ⊗ₘ
                (eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D e))) W
              (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) _ _
                (s ⊗ₜ[Γ(Y, W)] t))) :=
          (congrArg _ ((happ _ _ _).trans (congrArg _ (happ _ _ _)))).trans
            ((Scheme.Modules.eqToHom_app_eqToHom_symm_app _ W _).trans
              (congrArg _ (congrArg (fun ψ : ((((gradedSymmetricAlgebra Y).obj D).obj.X d) ⊗
                    (((gradedSymmetricAlgebra Y).obj D).obj.X e)) ⟶
                  (((SheafOfModules.symmetricPower Y.sheaf d).obj D.obj) ⊗
                    ((SheafOfModules.symmetricPower Y.sheaf e).obj D.obj))
                => Scheme.Modules.Hom.app ψ W
                  (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) _ _
                    (s ⊗ₜ[Γ(Y, W)] t)))
                (TauCeti.eqToHom_tensorHom_eqToHom _ _).symm)))
      _ = Scheme.Modules.Hom.app (SheafOfModules.symmetricPowerMul D.obj d e) W
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) _ _
              (((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D d)).app W s) ⊗ₜ[Γ(Y, W)]
                ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D e)).app W t))) :=
          congrArg _ (hμtensor _ _ _ _)
  have ha : ∀ (n : ℕ) (w : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf)
        D.obj.val (op W)).symmetricPower n)
      (u : Γ((((gradedSymmetricAlgebra Y).obj D).obj.X n), W)),
      PresheafOfModules.Hom.app' (R := Y.presheaf) (SheafOfModules.symmetricPowerUnit n D.obj)
          (op W) w =
        ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D n)).app W) u →
      Scheme.Modules.Hom.app (SheafOfModules.symmetricPowerIso n D.obj).hom W
          (((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D n)).app W) u) =
        ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
          ((PresheafOfModulesOfCommRing.symmetricPower n).obj D.obj.val)).app (Opposite.op W) w := by
    intro n w u hw
    rw [← hw, SheafOfModules.symmetricPowerUnit_app]
    have h := congrArg (fun ψ => Scheme.Modules.Hom.app ψ W
        (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
          ((PresheafOfModulesOfCommRing.symmetricPower n).obj D.obj.val)).app (Opposite.op W) w))
      (Iso.inv_hom_id (SheafOfModules.symmetricPowerIso n D.obj))
    exact (happ _ _ _).symm.trans h
  have hμS : ((Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj))
          ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
          ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)).val.app (Opposite.op W))
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W)
          ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
            ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val))
          ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
            ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))
          ((((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
              ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)).app (Opposite.op W) sx) ⊗ₜ[Γ(Y, W)]
            (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
              ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)).app (Opposite.op W) sy))) =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
        (((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val ⊗
          (PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))).app (Opposite.op W)
        (sx ⊗ₜ[Γ(Y, W)] sy) := by
    have hEqm : (((TauCeti.SheafOfModules.sheafificationForgetAdjunction (R := Y.sheaf)).unit.app
            ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val) ⊗ₘ
          (TauCeti.SheafOfModules.sheafificationForgetAdjunction (R := Y.sheaf)).unit.app
            ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)) ≫
        Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))
          ((PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).obj
            ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val))
          ((PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).obj
            ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)) ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).map
          (Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj))
            ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
            ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))) =
        (TauCeti.SheafOfModules.sheafificationForgetAdjunction (R := Y.sheaf)).unit.app
          (((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val ⊗
            (PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)) := by
      have h := Adjunction.unit_app_tensor_comp_map_δ
        (adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction (R := Y.sheaf))
        ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
        ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)
      have h2 : (((TauCeti.SheafOfModules.sheafificationForgetAdjunction (R := Y.sheaf)).unit.app
              (((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val ⊗
                (PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)) ≫
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).map
              (Functor.OplaxMonoidal.δ
                (PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj))
                ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
                ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))) ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).map
            (Functor.LaxMonoidal.μ
              (PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj))
              ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
              ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))) =
        (TauCeti.SheafOfModules.sheafificationForgetAdjunction (R := Y.sheaf)).unit.app
          (((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val ⊗
            (PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)) := by
        rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      exact (congrArg (fun f => f ≫ (SheafOfModules.forget
            (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).map
          (Functor.LaxMonoidal.μ
            (PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj))
            ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
            ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))) h.symm).trans h2
    have hEq := ConcreteCategory.congr_hom
      (congrArg (fun ψ : (((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val) ⊗
          ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)) ⟶
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).obj
          ((PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).obj
            (((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val) ⊗
              ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)))
      => ψ.app (Opposite.op W)) hEqm) (sx ⊗ₜ[Γ(Y, W)] sy)
    simp only [CategoryTheory.CategoryStruct.comp_apply,
      TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app] at hEq
    rw [hμ W ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
          ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val))
        ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
          ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))]
    exact (congrArg (fun w => (((SheafOfModules.forget
            (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).map
          (Functor.LaxMonoidal.μ
            (PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj))
            ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
            ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))).app (Opposite.op W))
        (((Functor.LaxMonoidal.μ (SheafOfModules.forget
            (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) _ _).app (Opposite.op W)) w))
      (ModuleCat.MonoidalCategory.tensorHom_tmul
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).unit.app
            ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)).app (Opposite.op W))
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).unit.app
            ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)).app (Opposite.op W))
        sx sy)).symm.trans hEq
  have hσz : (Scheme.Modules.symmetricPowerSectionsIso D.obj hW (d + e)).hom z =
      ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
          D (d + e))).app W)
        (GradedMonoid.GMul.mul (A := fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W))
          s t) := by
    have hnat := ConcreteCategory.congr_hom
      (congrArg (fun ψ : (((PresheafOfModulesOfCommRing.symmetricPower d).obj
            D.obj.val) ⊗
          ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)) ⟶
        (SheafOfModules.forget Y.ringCatSheaf).obj
          ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
            ((PresheafOfModulesOfCommRing.symmetricPower (d + e)).obj D.obj.val))
        => ψ.app (Opposite.op W))
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 Y.ringCatSheaf.obj)).unit.naturality
          (PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e)))
        (sx ⊗ₜ[Γ(Y, W)] sy)
    have hnat2 : ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
          ((PresheafOfModulesOfCommRing.symmetricPower (d + e)).obj D.obj.val)).app
            (Opposite.op W)
          ((PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e).app
            (Opposite.op W) (sx ⊗ₜ[Γ(Y, W)] sy)) =
        ((((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
            (PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e)).val.app
              (Opposite.op W))
          (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
            (((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val ⊗
              (PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))).app
                (Opposite.op W) (sx ⊗ₜ[Γ(Y, W)] sy))) :=
      ConcreteCategory.congr_hom
        (congrArg (fun ψ : (((PresheafOfModulesOfCommRing.symmetricPower d).obj
              D.obj.val) ⊗
            ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)) ⟶
          (SheafOfModules.forget Y.ringCatSheaf).obj
            ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
              ((PresheafOfModulesOfCommRing.symmetricPower (d + e)).obj D.obj.val))
          => ψ.app (Opposite.op W))
          ((PresheafOfModules.sheafificationAdjunction
            (𝟙 Y.ringCatSheaf.obj)).unit.naturality
            (PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e)))
          (sx ⊗ₜ[Γ(Y, W)] sy)
    have stepA : ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
          ((PresheafOfModulesOfCommRing.symmetricPower (d + e)).obj D.obj.val)).app
            (Opposite.op W) z =
        ((((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
            (PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e)).val.app
              (Opposite.op W))
          (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
            (((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val ⊗
              (PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))).app
                (Opposite.op W) (sx ⊗ₜ[Γ(Y, W)] sy))) :=
      (congrArg (fun u => ((PresheafOfModules.sheafificationAdjunction
          (𝟙 Y.ringCatSheaf.obj)).unit.app
            ((PresheafOfModulesOfCommRing.symmetricPower (d + e)).obj D.obj.val)).app
              (Opposite.op W) u)
        (hzdef.trans (ConcreteCategory.congr_hom
          (PresheafOfModulesOfCommRing.symmetricPowerMul_app D.obj.val d e
            (Opposite.op W)) (sx ⊗ₜ[Γ(Y, W)] sy)).symm)).trans hnat2
    have stepB : ((((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
            (PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e)).val.app
              (Opposite.op W))
          (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
            (((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val ⊗
              (PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))).app
                (Opposite.op W) (sx ⊗ₜ[Γ(Y, W)] sy))) =
        ((((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
            (PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e)).val.app
              (Opposite.op W))
          (((Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj))
              ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
              ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)).val.app
                (Opposite.op W))
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W)
              ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
                ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val))
              ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
                ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))
              ((((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
                  ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)).app
                    (Opposite.op W) sx) ⊗ₜ[Γ(Y, W)]
                (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
                  ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)).app
                    (Opposite.op W) sy))))) :=
      congrArg _ hμS.symm
    have stepC : ((((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
            (PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e)).val.app
              (Opposite.op W))
          (((Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj))
              ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
              ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)).val.app
                (Opposite.op W))
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W)
              ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
                ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val))
              ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
                ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val))
              ((((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
                  ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)).app
                    (Opposite.op W) sx) ⊗ₜ[Γ(Y, W)]
                (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
                  ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)).app
                    (Opposite.op W) sy))))) =
        ((((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
            (PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e)).val.app
              (Opposite.op W))
          (((Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj))
              ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
              ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)).val.app
                (Opposite.op W))
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) _ _
              ((Scheme.Modules.Hom.app (SheafOfModules.symmetricPowerIso d D.obj).hom W
                  (((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
                    D d)).app W) s)) ⊗ₜ[Γ(Y, W)]
                ((Scheme.Modules.Hom.app (SheafOfModules.symmetricPowerIso e D.obj).hom W
                  (((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
                    D e)).app W) t))))))) :=
      congrArg _ (congrArg _ (congrArg _ (congrArg₂ (fun u v => u ⊗ₜ[Γ(Y, W)] v)
        (ha d sx s hx).symm (ha e sy t hy).symm)))
    have stepD : ((((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
            (PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e)).val.app
              (Opposite.op W))
          (((Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj))
              ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
              ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)).val.app
                (Opposite.op W))
            (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) _ _
              ((Scheme.Modules.Hom.app (SheafOfModules.symmetricPowerIso d D.obj).hom W
                  (((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
                    D d)).app W) s)) ⊗ₜ[Γ(Y, W)]
                ((Scheme.Modules.Hom.app (SheafOfModules.symmetricPowerIso e D.obj).hom W
                  (((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
                    D e)).app W) t))))))) =
        ((((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
            (PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e)).val.app
              (Opposite.op W))
          (((Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj))
              ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
              ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)).val.app
                (Opposite.op W))
            (Scheme.Modules.Hom.app
              ((SheafOfModules.symmetricPowerIso d D.obj).hom ⊗ₘ
                (SheafOfModules.symmetricPowerIso e D.obj).hom) W
              (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) _ _
                (((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
                    D d)).app W s) ⊗ₜ[Γ(Y, W)]
                  ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
                    D e)).app W t))))) ) :=
      congrArg _ (congrArg _ (hμtensor _ _ _ _).symm)
    have stepE : ((SheafOfModules.symmetricPowerIso (d + e) D.obj).inv.val.app (Opposite.op W))
          ((((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
              (PresheafOfModulesOfCommRing.symmetricPowerMul D.obj.val d e)).val.app
                (Opposite.op W))
            (((Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj))
                ((PresheafOfModulesOfCommRing.symmetricPower d).obj D.obj.val)
                ((PresheafOfModulesOfCommRing.symmetricPower e).obj D.obj.val)).val.app
                  (Opposite.op W))
              (Scheme.Modules.Hom.app
                ((SheafOfModules.symmetricPowerIso d D.obj).hom ⊗ₘ
                  (SheafOfModules.symmetricPowerIso e D.obj).hom) W
                (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) _ _
                  (((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
                      D d)).app W s) ⊗ₜ[Γ(Y, W)]
                    ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
                      D e)).app W t)))))) =
        ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
            D (d + e))).app W)
          (GradedMonoid.GMul.mul (A := fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W))
            s t) := by
      rw [hGMul, SheafOfModules.symmetricPowerMul_def]
      simp only [happ]
      try rfl
    exact ((hunit_eq D.obj W hW (d + e) z).symm.trans
      (SheafOfModules.symmetricPowerUnit_app (d + e) D.obj (Opposite.op W) z)).trans
      ((congrArg (fun u => ((SheafOfModules.symmetricPowerIso (d + e) D.obj).inv.val.app
          (Opposite.op W)) u)
        (stepA.trans (stepB.trans (stepC.trans stepD)))).trans stepE)
  have hσxp : (Scheme.Modules.symmetricPowerSectionsIso D.obj hW (d + e)).hom xp =
      ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X
          D (d + e))).app W)
        (GradedMonoid.GMul.mul (A := fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W))
          s t) := by
    rw [← hunit_eq D.obj W hW (d + e) xp, hxp]
  have hzx : z = xp := by
    have h := congrArg (fun u => (Scheme.Modules.symmetricPowerSectionsIso D.obj hW (d + e)).inv u)
      (hσz.trans hσxp.symm)
    rwa [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at h
  rw [← hzx]
  exact hzval


/-- Homogeneous sections of a linearized graded symmetric algebra over an affine open multiply
weights: the product of a degree-`d` section of rank-one character weight `k` and a degree-`e`
section of rank-one character weight `l` has degree `d + e` and rank-one character weight
`k + l`. -/
@[blueprint "symmetric_coordinate_weight_mul_mem"]
theorem symmetricCoordinateWeight_mul_mem_rankOne {R : Type} [CommRing R] {Y : Scheme}
    (y : Y ⟶ Spec (CommRingCat.of R))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk y)]
    (D : QuasicoherentSheaf Y)
    (L : CoherentLinearizationGeneral (G := Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1)))
      y D.obj)
    (W : Y.Opens) (hW : IsAffineOpen W) {d e : ℕ} {k l : ℤ}
    {s : Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, W)}
    {t : Γ(((gradedSymmetricAlgebra Y).obj D).obj.X e, W)}
    (hs : s ∈ symmetricCoordinateWeight y D L W d
      (rankOneTorusCharacterOnOpen (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
        ⊤ k))
    (ht : t ∈ symmetricCoordinateWeight y D L W e
      (rankOneTorusCharacterOnOpen (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
        ⊤ l)) :
    GradedMonoid.GMul.mul (A := fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W)) s t ∈
      symmetricCoordinateWeight y D L W (d + e)
        (rankOneTorusCharacterOnOpen (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
          ⊤ (k + l)) := by
  obtain ⟨h1, hh1⟩ := hs
  obtain ⟨h2, hh2⟩ := ht
  haveI : ∀ {P : Scheme} (g : P ⟶ Y),
      SheafOfModules.IsQuasicoherent ((Scheme.Modules.pullback g).obj D.obj) :=
    fun {P} g ↦ AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback g D.obj

  obtain ⟨sx, hx⟩ : ∃ sx : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val
        (op W)).symmetricPower d,
      PresheafOfModules.Hom.app' (R := Y.presheaf) (SheafOfModules.symmetricPowerUnit d D.obj)
          (op W) sx =
        ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D d)).app W) s :=
    ⟨_, symmetricPowerSections_unit_aux D W hW d _⟩
  obtain ⟨sy, hy⟩ : ∃ sy : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val
        (op W)).symmetricPower e,
      PresheafOfModules.Hom.app' (R := Y.presheaf) (SheafOfModules.symmetricPowerUnit e D.obj)
          (op W) sy =
        ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D e)).app W) t :=
    ⟨_, symmetricPowerSections_unit_aux D W hW e _⟩
  obtain ⟨xp, hxp⟩ : ∃ xp : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val
        (op W)).symmetricPower (d + e),
      PresheafOfModules.Hom.app' (R := Y.presheaf)
          (SheafOfModules.symmetricPowerUnit (d + e) D.obj) (op W) xp =
        ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D (d + e))).app W)
          (GradedMonoid.GMul.mul (A := fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W))
            s t) :=
    ⟨_, symmetricPowerSections_unit_aux D W hW (d + e) _⟩
  have hprod : xp.val = sx.val * sy.val :=
    gradedSymmetricSections_val_mul_aux D W hW sx sy xp hx hy hxp
  have hχ : ∀ k l : ℤ,
      rankOneTorusCharacterOnOpen (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
          ⊤ (k + l) =
        rankOneTorusCharacterOnOpen (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
            ⊤ k *
          rankOneTorusCharacterOnOpen (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
            ⊤ l := by
    intro k l
    have hsingle : MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (k + l))) (1 : R) =
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) k)) (1 : R) *
          MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) l)) (1 : R) := by
      rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, Finsupp.single_add]
      simp
    have hcast : ∀ {S T : Scheme} (h : S = T) (sx sy : Γ(S, ⊤)),
        (h ▸ (sx * sy) : Γ(T, ⊤)) = (h ▸ sx : Γ(T, ⊤)) * (h ▸ sy : Γ(T, ⊤)) := by
      intro S T h sx sy
      subst h
      rfl
    set F : MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ)) →
        Γ((Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left, ⊤) :=
      fun χ => (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left.presheaf.map
          (TopologicalSpace.Opens.leTop ⊤).op
        (Scheme.Hom.appTop (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
          ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
            (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))))).inv χ))) with hFdef
    have hF : ∀ b : ℤ,
        rankOneTorusCharacterOnOpen (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
            ⊤ b =
          F (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 b)) (1 : R)) :=
      fun b => rfl
    rw [hF, hF, hF]
    exact (congrArg F hsingle).trans (by
      simp only [hFdef, map_mul]
      rw [hcast]
      simp only [map_mul])
  have hc : ∀ {P : Scheme} (q : P ⟶ Y) (gf : P ⟶ (Grp.X
        (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) (k l : ℤ),
      P.presheaf.map (q ⁻¹ᵁ W).leTop.op
          (gf.appTop (rankOneTorusCharacterOnOpen
            (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ (k + l))) =
        P.presheaf.map (q ⁻¹ᵁ W).leTop.op
          (gf.appTop (rankOneTorusCharacterOnOpen
            (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ k)) *
        P.presheaf.map (q ⁻¹ᵁ W).leTop.op
          (gf.appTop (rankOneTorusCharacterOnOpen
            (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ l)) := by
    intro P q gf k l
    rw [hχ k l]
    simp only [map_mul]
  set G : Over (Spec (CommRingCat.of R)) :=
    Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1)) with hGdef
  set P : Scheme := (G ⊗ Over.mk y).left with hPdef
  set a : P ⟶ Y := (Over.forget (Spec (CommRingCat.of R))).map
    (ModObj.smul (M := G) (X := Over.mk y)) with hadef
  set q : P ⟶ Y := (Over.forget (Spec (CommRingCat.of R))).map (snd G (Over.mk y)) with hqdef
  set gf : P ⟶ G.left := (Over.forget (Spec (CommRingCat.of R))).map (fst G (Over.mk y)) with hgf
  set Liso : (Scheme.Modules.pullback a).obj D.obj ≅ (Scheme.Modules.pullback q).obj D.obj :=
    L.pullbackIso with hLisodef
  have hWq : AlgebraicGeometry.IsAffineOpen (q ⁻¹ᵁ W) := by
    haveI : MorphismProperty.IsStableUnderBaseChangeAlong (@IsAffineHom) y :=
      ⟨fun sq hg => AlgebraicGeometry.isAffineHom_isStableUnderBaseChange.of_isPullback sq hg⟩
    haveI : IsAffineHom q := MorphismProperty.pullback_snd G.hom y inferInstance
    exact hW.preimage q
  have happ {X : Scheme} {M N K : X.Modules} {U : X.Opens}
      (φ : M ⟶ N) (ψ : N ⟶ K) (u : Γ(M, U)) :
      Scheme.Modules.Hom.app (φ ≫ ψ) U u =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U u) := by
    simp only [Scheme.Modules.Hom.app_apply]; rfl
  rw [← hx] at hh1
  rw [← hy] at hh2
  change Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackSymmetricPowerComparison a d).app D.obj ≫
        (SheafOfModules.symmetricPower P.sheaf d).map Liso.hom) (q ⁻¹ᵁ W)
      (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf d).obj D.obj) W
        (q ⁻¹ᵁ W) h1
        (PresheafOfModules.Hom.app' (R := Y.presheaf)
          (SheafOfModules.symmetricPowerUnit d D.obj) (op W) sx)) =
    (P.presheaf.map (q ⁻¹ᵁ W).leTop.op
      (gf.appTop (rankOneTorusCharacterOnOpen
        (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ k))) •
      Scheme.Modules.Hom.app ((Scheme.Modules.pullbackSymmetricPowerComparison q d).app D.obj)
        (q ⁻¹ᵁ W)
        (q.pullbackSections ((SheafOfModules.symmetricPower Y.sheaf d).obj D.obj) W
          (PresheafOfModules.Hom.app' (R := Y.presheaf)
            (SheafOfModules.symmetricPowerUnit d D.obj) (op W) sx)) at hh1
  change Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackSymmetricPowerComparison a e).app D.obj ≫
        (SheafOfModules.symmetricPower P.sheaf e).map Liso.hom) (q ⁻¹ᵁ W)
      (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf e).obj D.obj) W
        (q ⁻¹ᵁ W) h2
        (PresheafOfModules.Hom.app' (R := Y.presheaf)
          (SheafOfModules.symmetricPowerUnit e D.obj) (op W) sy)) =
    (P.presheaf.map (q ⁻¹ᵁ W).leTop.op
      (gf.appTop (rankOneTorusCharacterOnOpen
        (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ l))) •
      Scheme.Modules.Hom.app ((Scheme.Modules.pullbackSymmetricPowerComparison q e).app D.obj)
        (q ⁻¹ᵁ W)
        (q.pullbackSections ((SheafOfModules.symmetricPower Y.sheaf e).obj D.obj) W
          (PresheafOfModules.Hom.app' (R := Y.presheaf)
            (SheafOfModules.symmetricPowerUnit e D.obj) (op W) sy)) at hh2
  simp only [happ] at hh1 hh2
  have hheq : h1 = h2 := proof_irrel h1 h2
  subst hheq
  haveI : Module Γ(P, q ⁻¹ᵁ W) Γ(((SheafOfModules.symmetricPower P.sheaf d).obj
      ((Scheme.Modules.pullback q).obj D.obj)), q ⁻¹ᵁ W) :=
    inferInstanceAs (Module Γ(P, q ⁻¹ᵁ W) ((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)).obj _))
  haveI : Module Γ(P, q ⁻¹ᵁ W) Γ(((SheafOfModules.symmetricPower P.sheaf e).obj
      ((Scheme.Modules.pullback q).obj D.obj)), q ⁻¹ᵁ W) :=
    inferInstanceAs (Module Γ(P, q ⁻¹ᵁ W) ((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)).obj _))
  set ck : Γ(P, q ⁻¹ᵁ W) := P.presheaf.map (q ⁻¹ᵁ W).leTop.op
    (gf.appTop (rankOneTorusCharacterOnOpen
      (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ k)) with hck
  set cl : Γ(P, q ⁻¹ᵁ W) := P.presheaf.map (q ⁻¹ᵁ W).leTop.op
    (gf.appTop (rankOneTorusCharacterOnOpen
      (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ l)) with hcl
  letI : Module Γ(P, q ⁻¹ᵁ W)
      (SymmetricAlgebra ↑(((TopologicalSpace.Opens.map q.base).op ⋙ P.sheaf.obj).obj (op W)) (PresheafOfModulesOfCommRing.obj (R := P.presheaf) ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))) :=
    inferInstanceAs (Module ↑(((TopologicalSpace.Opens.map q.base).op ⋙ P.sheaf.obj).obj (op W))
      (SymmetricAlgebra ↑(((TopologicalSpace.Opens.map q.base).op ⋙ P.sheaf.obj).obj (op W)) (PresheafOfModulesOfCommRing.obj (R := P.presheaf) ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))))
  have hv1 : SymmetricAlgebra.map Γ(P, q ⁻¹ᵁ W)
        (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)).map Liso.hom).hom)
        (SymmetricAlgebra.mapₛₗ
          ((ModuleCat.semilinearMapAddEquiv
            (CommRingCat.Hom.hom (P.presheaf.map (homOfLE h1).op))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback a).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullback a).obj D.obj).val.map (homOfLE h1).op))
          (SymmetricAlgebra.mapₛₗ
            ((ModuleCat.semilinearMapAddEquiv
              ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
              (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
              (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
                ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
              (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W)))
            sx.val)) =
      ck • ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app (op W)).hom
            (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app D.obj).val.app (op W))) d sx)).val := by
    have hh1' := (happ ((Scheme.Modules.pullbackSymmetricPowerComparison a d).app D.obj)
      ((SheafOfModules.symmetricPower P.sheaf d).map Liso.hom)
      (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf d).obj D.obj) W (q ⁻¹ᵁ W) h1
        (PresheafOfModules.Hom.app' (R := Y.presheaf)
          (SheafOfModules.symmetricPowerUnit d D.obj) (op W) sx))).symm.trans hh1
    have h := congrArg (fun u => (((Scheme.Modules.symmetricPowerSectionsIso
      ((Scheme.Modules.pullback q).obj D.obj) hWq d).inv u).val)) hh1'
    rw [symmetricPower_trans_a_aux D W a q h1 Liso.hom hWq d sx] at h
    simp only [Scheme.Modules.Hom.app_apply] at h
    rw [symmetricPowerPullback_unit_aux q D.obj d W sx] at h
    refine h.trans ?_
    refine Eq.trans (congrArg Subtype.val (symmetricPowerSections_smul_aux D W q hWq d ck (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app (op W)).hom
            (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app D.obj).val.app (op W))) d sx))) ?_
    exact Submodule.coe_smul ck (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app (op W)).hom
            (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app D.obj).val.app (op W))) d sx)
  have hv2 : SymmetricAlgebra.map Γ(P, q ⁻¹ᵁ W)
        (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)).map Liso.hom).hom)
        (SymmetricAlgebra.mapₛₗ
          ((ModuleCat.semilinearMapAddEquiv
            (CommRingCat.Hom.hom (P.presheaf.map (homOfLE h1).op))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback a).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullback a).obj D.obj).val.map (homOfLE h1).op))
          (SymmetricAlgebra.mapₛₗ
            ((ModuleCat.semilinearMapAddEquiv
              ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
              (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
              (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
                ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
              (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W)))
            sy.val)) =
      cl • ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app (op W)).hom
            (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app D.obj).val.app (op W))) e sy)).val := by
    have hh2' := (happ ((Scheme.Modules.pullbackSymmetricPowerComparison a e).app D.obj)
      ((SheafOfModules.symmetricPower P.sheaf e).map Liso.hom)
      (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf e).obj D.obj) W (q ⁻¹ᵁ W) h1
        (PresheafOfModules.Hom.app' (R := Y.presheaf)
          (SheafOfModules.symmetricPowerUnit e D.obj) (op W) sy))).symm.trans hh2
    have h := congrArg (fun u => (((Scheme.Modules.symmetricPowerSectionsIso
      ((Scheme.Modules.pullback q).obj D.obj) hWq e).inv u).val)) hh2'
    rw [symmetricPower_trans_a_aux D W a q h1 Liso.hom hWq e sy] at h
    simp only [Scheme.Modules.Hom.app_apply] at h
    rw [symmetricPowerPullback_unit_aux q D.obj e W sy] at h
    refine h.trans ?_
    refine Eq.trans (congrArg Subtype.val (symmetricPowerSections_smul_aux D W q hWq e cl (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app (op W)).hom
            (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app D.obj).val.app (op W))) e sy))) ?_
    exact Submodule.coe_smul cl (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app (op W)).hom
            (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app D.obj).val.app (op W))) e sy)
  change sectionCharacterEquation a q _ _
    ((Scheme.Modules.pullbackSymmetricPowerComparison a (d + e)).app D.obj ≫
      (SheafOfModules.symmetricPower P.sheaf (d + e)).map Liso.hom)
    ((Scheme.Modules.pullbackSymmetricPowerComparison q (d + e)).app D.obj) W
    (P.presheaf.map (q ⁻¹ᵁ W).leTop.op
      (gf.appTop (rankOneTorusCharacterOnOpen
        (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ (k + l))))
    (((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D (d + e))).app W)
      (GradedMonoid.GMul.mul (A := fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W)) s t))
  refine ⟨h1, ?_⟩
  rw [← hxp,
    happ ((Scheme.Modules.pullbackSymmetricPowerComparison a (d + e)).app D.obj)
      ((SheafOfModules.symmetricPower P.sheaf (d + e)).map Liso.hom)
      (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf (d + e)).obj D.obj) W
        (q ⁻¹ᵁ W) h1
        (PresheafOfModules.Hom.app' (R := Y.presheaf)
          (SheafOfModules.symmetricPowerUnit (d + e) D.obj) (op W) xp))]
  have hsmulmul : ∀ (x y : SymmetricAlgebra ↑(P.presheaf.obj (op (q ⁻¹ᵁ W)))
        (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
          ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W))))
      (r s : ↑(P.presheaf.obj (op (q ⁻¹ᵁ W)))),
      (r • x) * (s • y) = (r * s) • (x * y) := by
    intro x y r s
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
    ring
  have hAB : ((Scheme.Modules.symmetricPowerSectionsIso
        ((Scheme.Modules.pullback q).obj D.obj) hWq (d + e)).inv)
        (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPower P.sheaf (d + e)).map Liso.hom)
          (q ⁻¹ᵁ W)
          (Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackSymmetricPowerComparison a (d + e)).app D.obj) (q ⁻¹ᵁ W)
            (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf (d + e)).obj D.obj) W
              (q ⁻¹ᵁ W) h1
              (PresheafOfModules.Hom.app' (R := Y.presheaf)
                (SheafOfModules.symmetricPowerUnit (d + e) D.obj) (op W) xp)))) =
      ((Scheme.Modules.symmetricPowerSectionsIso
        ((Scheme.Modules.pullback q).obj D.obj) hWq (d + e)).inv)
        ((P.presheaf.map (q ⁻¹ᵁ W).leTop.op
            (gf.appTop (rankOneTorusCharacterOnOpen
              (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ (k + l)))) •
          (Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackSymmetricPowerComparison q (d + e)).app D.obj) (q ⁻¹ᵁ W)
            (q.pullbackSections ((SheafOfModules.symmetricPower Y.sheaf (d + e)).obj D.obj) W
              (PresheafOfModules.Hom.app' (R := Y.presheaf)
                (SheafOfModules.symmetricPowerUnit (d + e) D.obj) (op W) xp)))) := by
    apply Subtype.ext
    rw [symmetricPower_trans_a_aux D W a q h1 Liso.hom hWq (d + e) xp, hprod]
    simp only [map_mul]
    refine Eq.trans (map_mul (SymmetricAlgebra.map Γ(P, q ⁻¹ᵁ W)
      (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)).map Liso.hom).hom)) (SymmetricAlgebra.mapₛₗ
          ((ModuleCat.semilinearMapAddEquiv
            (CommRingCat.Hom.hom (P.presheaf.map (homOfLE h1).op))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback a).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullback a).obj D.obj).val.map (homOfLE h1).op))
          (SymmetricAlgebra.mapₛₗ
            ((ModuleCat.semilinearMapAddEquiv
              ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
              (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
              (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
                ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
              (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W)))
            sx.val)) (SymmetricAlgebra.mapₛₗ
          ((ModuleCat.semilinearMapAddEquiv
            (CommRingCat.Hom.hom (P.presheaf.map (homOfLE h1).op))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback a).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullback a).obj D.obj).val.map (homOfLE h1).op))
          (SymmetricAlgebra.mapₛₗ
            ((ModuleCat.semilinearMapAddEquiv
              ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
              (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
              (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
                ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
              (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W)))
            sy.val))) ?_
    refine Eq.trans (congrArg₂ (· * ·) hv1 hv2) ?_
    refine Eq.trans (hsmulmul _ _ ck cl) ?_
    simp only [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply]
    refine Eq.trans (congrArg ((ck * cl) • ·)
      (map_mul (SymmetricAlgebra.mapₛₗ ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app (op W)).hom
            (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app D.obj).val.app (op W)))) sx.val sy.val).symm) ?_
    rw [← hprod]
    refine Eq.trans ?_ (((congrArg
      (fun u => (((Scheme.Modules.symmetricPowerSectionsIso
        ((Scheme.Modules.pullback q).obj D.obj) hWq (d + e)).inv u).val))
      (congrArg (fun u => (P.presheaf.map (q ⁻¹ᵁ W).leTop.op
      (gf.appTop (rankOneTorusCharacterOnOpen
        (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ (k + l)))) • u) (symmetricPowerPullback_unit_aux q D.obj (d + e) W xp))).trans
      (congrArg Subtype.val (symmetricPowerSections_smul_aux D W q hWq (d + e) _ (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app (op W)).hom
            (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app D.obj).val.app (op W))) (d + e) xp)))).symm)
    refine Eq.trans ?_ (Submodule.coe_smul _ _)
    rw [hc q gf k l]
    exact congrArg (fun u : SymmetricAlgebra ↑(((TopologicalSpace.Opens.map q.base).op ⋙ P.sheaf.obj).obj (op W)) (PresheafOfModulesOfCommRing.obj (R := P.presheaf) ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W))) => (P.presheaf.map (q ⁻¹ᵁ W).leTop.op (gf.appTop (rankOneTorusCharacterOnOpen (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ k)) * P.presheaf.map (q ⁻¹ᵁ W).leTop.op (gf.appTop (rankOneTorusCharacterOnOpen (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) ⊤ l))) • u) (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply _ (d + e) xp).symm
  have h2' := congrArg (fun u => (Scheme.Modules.symmetricPowerSectionsIso
    ((Scheme.Modules.pullback q).obj D.obj) hWq (d + e)).hom u) hAB
  refine Eq.trans (Iso.inv_hom_id_apply
    (Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj D.obj)
      hWq (d + e)) _).symm ?_
  refine Eq.trans h2' ?_
  exact Iso.inv_hom_id_apply
    (Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj D.obj)
      hWq (d + e)) _

set_option linter.style.haveILetI false in
/-- For an embedded relative GIT chamber datum whose ambient graded algebra is the symmetric
algebra of a quasi-coherent sheaf `D` on the base, a point `ξ` is semistable for a selected twist
`r` exactly when, in the chart of the relative Proj over some affine open `W` of the base
containing the image of `ξ`, some homogeneous section of positive degree `d` over `W` in the
weight set for `d * r` lies outside the homogeneous prime of that image point. -/
@[blueprint "semistable_locus_iff_weight_section_nonvanishing"]
theorem EmbeddedRelativeGitChamberData.mem_semistableLocus_iff
    {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    {p : Over.mk x ⟶ Over.mk y} (D : QuasicoherentSheaf Y)
    {i : X ⟶ ((gradedSymmetricAlgebra Y).obj D).obj.relativeProj} [IsClosedImmersion i]
    {hi : i ≫ ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase = p.left}
    {weight : (W : Y.Opens) → (d : ℕ) → ℤ →
      Set Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, W)}
    {m : ℕ} {a : Fin m → ℤ}
    (c : EmbeddedRelativeGitChamberData x y p ((gradedSymmetricAlgebra Y).obj D).obj i hi
      weight m a)
    (r : ℤ) (hr : r ∈ c.chamber.twists) (ξ : X) :
    ξ ∈ c.chamber.semistableLocus r hr ↔
      ∃ (W : Y.AffineZariskiSite)
        (z : Proj (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens)),
        ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f W z = i ξ ∧
        ∃ d : ℕ, 0 < d ∧ ∃ t ∈ weight W.toOpens d ((d : ℤ) * r),
          DirectSum.of (fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W.toOpens)) d t ∉
            z.asHomogeneousIdeal.toIdeal := by
  have bridge : ∀ (W : Y.AffineZariskiSite) (d : ℕ)
      (t : Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, W.toOpens))
      (z : Proj (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens)),
      ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f W z = i ξ →
      (ξ ∈ ((Scheme.Modules.pullback i).obj
          (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ))).nonvanishingLocus
        (restrictedProjCoordinateSection ((gradedSymmetricAlgebra Y).obj D).obj i p.left hi
          W.toOpens d t)
      ↔ DirectSum.of (fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W.toOpens)) d t ∉
          z.asHomogeneousIdeal.toIdeal) := by
    intro W d t z hz
    have htop : ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase ⁻¹ᵁ W.toOpens =
        ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f W ''ᵁ ⊤ := by
      rw [CategoryTheory.CommMon.relativeProjToBase_preimage,
        Scheme.Hom.image_top_eq_opensRange]
    letI : AlgebraicGeometry.IsOpenImmersion
        (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f W) :=
      CategoryTheory.CommMon.isOpenImmersion_relativeProjCover_f _ _
    letI := TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_restrict
      (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f W)
      (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ))
    set σrel : Γ(((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ),
        ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase ⁻¹ᵁ W.toOpens) :=
      ((((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToTwistingSheaf
        (j := d) (n := (d : ℤ)) rfl).app W.toOpens t) with hσrel
    set σ' : Γ(((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ),
        (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f W) ''ᵁ ⊤) :=
      (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ)).presheaf.map
        (CategoryTheory.eqToHom htop.symm).op σrel with hσ'
    set s_restr := (Scheme.Modules.restrictAppIso
      (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f W)
      (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ)) ⊤).inv σ' with hsrestr
    have hξW : ξ ∈ p.left ⁻¹ᵁ W.toOpens := by
      have h1 : i ξ ∈ ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase ⁻¹ᵁ
          W.toOpens := by
        rw [← hz, CategoryTheory.CommMon.relativeProjToBase_preimage]
        exact (Scheme.Hom.mem_opensRange).mpr ⟨z, rfl⟩
      have h2 : (i ≫ ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase) ξ ∈
          W.toOpens := h1
      rwa [hi] at h2
    have hcover := AlgebraicGeometry.Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top
      (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens)
      ((CategoryTheory.CommMon.isGeneratedInDegreeOne_iff.mp
        (TauCeti.AlgebraicGeometry.isGeneratedInDegreeOne_gradedSymmetricAlgebra D))
        W.toOpens W.property)
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
        (Proj (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens))
        (AlgebraicGeometry.Proj.twistingSheaf
          (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens) (d : ℤ)) :=
      AlgebraicGeometry.Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun a : (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens) 1 =>
          (a : DirectSum ℕ fun n => Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W.toOpens)))
        (fun a => a.2) hcover (d : ℤ)
    have hπ := ((gradedSymmetricAlgebra Y).obj D).obj.π_app_relativeProjToTwistingSheaf_app
      (n := (d : ℤ)) rfl W t
    rw [← hσrel] at hπ
    have hsec : ((((gradedSymmetricAlgebra Y).obj D).obj.restrictRelativeProjTwistingSheafIso
          (d : ℤ) W).hom.app ⊤ s_restr) =
        AlgebraicGeometry.Proj.toTwistingSheaf
          (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens) rfl ⊤
          ⟨DirectSum.of _ d t,
            ((gradedSymmetricAlgebra Y).obj D).obj.of_mem_gradedSectionsGrading d t⟩ := by
      rw [hsrestr, CategoryTheory.CommMon.restrictRelativeProjTwistingSheafIso_hom]
      refine Eq.trans (TauCeti.ModulesGlueData.restrictGluedHom_app_apply _ W ⊤ _) ?_
      have hinv : (Scheme.Modules.restrictAppIso
            (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f W)
            (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ)) ⊤).inv
          σ' = σ' := rfl
      have hnat : Scheme.Modules.Hom.app ((((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheafGlueData (d : ℤ)).π W) (CategoryTheory.Limits.colimit.ι (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjGluingData.functor) W ''ᵁ ⊤) σ' = ((Scheme.Modules.pushforward (CategoryTheory.Limits.colimit.ι (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjGluingData.functor) W)).obj (AlgebraicGeometry.Proj.twistingSheaf (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens) (d : ℤ))).presheaf.map (CategoryTheory.eqToHom htop.symm).op (Scheme.Modules.Hom.app ((((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheafGlueData (d : ℤ)).π W) (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase ⁻¹ᵁ W.toOpens) σrel) :=
        Scheme.Modules.Hom.naturality_apply _ _ _
      rw [hinv, hnat, hπ]
      exact AlgebraicGeometry.Proj.res_toTwistingSheaf _ _ _
    have h1 : (ξ ∈ ((Scheme.Modules.pullback i).obj
          (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ))).nonvanishingLocus
        (restrictedProjCoordinateSection ((gradedSymmetricAlgebra Y).obj D).obj i p.left hi
          W.toOpens d t)
      ↔ i ξ ∈ (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf
          (d : ℤ)).nonvanishingLocus σrel) := by
      have hrw : restrictedProjCoordinateSection ((gradedSymmetricAlgebra Y).obj D).obj i p.left hi
          W.toOpens d t =
        i.pullbackSectionsLE
          (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ))
          (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase ⁻¹ᵁ W.toOpens)
          (p.left ⁻¹ᵁ W.toOpens)
          (by rw [← Scheme.Hom.comp_preimage, hi]) σrel := rfl
      have hpl : ((Scheme.Modules.pullback i).obj
            (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ))).nonvanishingLocus
          (i.pullbackSectionsLE
            (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ))
            (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase ⁻¹ᵁ W.toOpens)
            (p.left ⁻¹ᵁ W.toOpens) (by rw [← Scheme.Hom.comp_preimage, hi]) σrel)
        = (p.left ⁻¹ᵁ W.toOpens) ⊓ i ⁻¹ᵁ
            (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf
              (d : ℤ)).nonvanishingLocus σrel :=
        Scheme.Hom.nonvanishingLocus_pullbackSectionsLE _ _ σrel
      rw [hrw, hpl]
      exact ⟨fun h => h.2, fun h => ⟨hξW, h⟩⟩
    have hgmem : i ξ ∈ (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f W) ''ᵁ ⊤ := by
      rw [Scheme.Hom.image_top_eq_opensRange, ← hz]
      exact (Scheme.Hom.mem_opensRange).mpr ⟨z, rfl⟩
    have h2 : (i ξ ∈ (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf
          (d : ℤ)).nonvanishingLocus σrel
      ↔ z ∈ ((((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf
          (d : ℤ)).restrict (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f
            W)).nonvanishingLocus s_restr) := by
      have hmap : (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf
            (d : ℤ)).nonvanishingLocus
          ((((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf
            (d : ℤ)).presheaf.map (CategoryTheory.eqToHom htop.symm).op σrel)
        = ((((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f W) ''ᵁ ⊤) ⊓
            (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf
              (d : ℤ)).nonvanishingLocus σrel :=
        Scheme.Modules.nonvanishingLocus_map _ _
      rw [hsrestr, Scheme.Hom.nonvanishingLocus_restrictAppIso_inv, hσ', hmap]
      exact ⟨fun h => ⟨by rw [hz]; exact hgmem, by rw [hz]; exact h⟩, fun h => by rw [← hz]; exact h.2⟩
    have h3 : (z ∈ ((((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf
          (d : ℤ)).restrict (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f
            W)).nonvanishingLocus s_restr
      ↔ z ∈ (AlgebraicGeometry.Proj.twistingSheaf
          (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens)
          (d : ℤ)).nonvanishingLocus
        (AlgebraicGeometry.Proj.toTwistingSheaf
          (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens) rfl ⊤
          ⟨DirectSum.of _ d t,
            ((gradedSymmetricAlgebra Y).obj D).obj.of_mem_gradedSectionsGrading d t⟩)) := by
      have hhom : (AlgebraicGeometry.Proj.twistingSheaf
            (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens)
            (d : ℤ)).nonvanishingLocus
          ((((gradedSymmetricAlgebra Y).obj D).obj.restrictRelativeProjTwistingSheafIso
            (d : ℤ) W).hom.app ⊤ s_restr)
        = ((((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf
            (d : ℤ)).restrict (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f
              W)).nonvanishingLocus s_restr :=
        @Scheme.Modules.nonvanishingLocus_hom_app _ _
          (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_restrict
            (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f W)
            (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ))) _
          (AlgebraicGeometry.Proj.isInvertible_twistingSheaf_of_iSup_eq_top
            (fun a : (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens) 1 =>
              (a : DirectSum ℕ fun n => Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W.toOpens)))
            (fun a => a.2) hcover (d : ℤ))
          ((((gradedSymmetricAlgebra Y).obj D).obj.restrictRelativeProjTwistingSheafIso
            (d : ℤ) W)) _ s_restr
      rw [← hsec]
      exact Iff.of_eq (congrArg (fun U => z ∈ U) hhom.symm)
    have h4 : (z ∈ (AlgebraicGeometry.Proj.twistingSheaf
          (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens)
          (d : ℤ)).nonvanishingLocus
        (AlgebraicGeometry.Proj.toTwistingSheaf
          (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens) rfl ⊤
          ⟨DirectSum.of _ d t,
            ((gradedSymmetricAlgebra Y).obj D).obj.of_mem_gradedSectionsGrading d t⟩)
      ↔ DirectSum.of (fun n ↦ Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W.toOpens)) d t ∉
          z.asHomogeneousIdeal.toIdeal) := by
      rw [AlgebraicGeometry.Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
        (fun a : (((gradedSymmetricAlgebra Y).obj D).obj.gradedSectionsGrading W.toOpens) 1 =>
          (a : DirectSum ℕ fun n => Γ(((gradedSymmetricAlgebra Y).obj D).obj.X n, W.toOpens)))
        (fun a => a.2) hcover d
        ⟨DirectSum.of _ d t,
          ((gradedSymmetricAlgebra Y).obj D).obj.of_mem_gradedSectionsGrading d t⟩,
        AlgebraicGeometry.Proj.mem_basicOpen]
      exact Iff.rfl
    exact h1.trans (h2.trans (h3.trans h4))
  constructor
  · intro hξ
    rw [← (c.coordinateChamber r hr).semistableLocus_eq_coordinate] at hξ
    simp only [TopologicalSpace.Opens.mem_iSup] at hξ
    obtain ⟨Waff, d, hd, u, hu⟩ := hξ
    obtain ⟨j, _hjinj, hjd⟩ := (c.coordinateChamber r hr).coordinateMap_spec Waff
    obtain ⟨hrange, hseq⟩ := hjd d
    have hmem : (⟨j u.1, j.map_mem u.2⟩ :
        (c.coordinateQuotient.ideal Waff).quotientGrading d) ∈
        Set.range (fun s : {s : Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, Waff.1) //
            s ∈ weight Waff.1 d ((d : ℤ) * r)} =>
          (⟨Ideal.Quotient.mk (c.coordinateQuotient.ideal Waff).toIdeal
            (DirectSum.of _ d s.1),
            TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
              (((gradedSymmetricAlgebra Y).obj D).obj.of_mem_gradedSectionsGrading d s.1)⟩ :
            (c.coordinateQuotient.ideal Waff).quotientGrading d)) := by
      have h1mem : (⟨j u.1, j.map_mem u.2⟩ :
          (c.coordinateQuotient.ideal Waff).quotientGrading d) ∈
          Set.range (fun s : (c.coordinateChamber r hr).coordinateAlgebra.obj.gradedSectionsGrading
              Waff.1 d =>
            (⟨j s.1, j.map_mem s.2⟩ : (c.coordinateQuotient.ideal Waff).quotientGrading d)) :=
        ⟨u, rfl⟩
      exact hrange ▸ h1mem
    obtain ⟨⟨t, htwt⟩, htclass⟩ := hmem
    dsimp only at htclass
    have hsecEq' : c.chamber.sectionMap r hr Waff d
        ⟨CommMon.gradedSectionsGradedHom (c.coordinateChamber r hr).coordinateMap Waff.1 u.1,
          (CommMon.gradedSectionsGradedHom (c.coordinateChamber r hr).coordinateMap
            Waff.1).map_mem u.2⟩ =
      (c.twistingIso d).hom.app (p.left ⁻¹ᵁ Waff.1)
        (c.coordinateQuotient.restrict Waff d ⟨j u.1, j.map_mem u.2⟩) := hseq u
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (c.chamber.gradedSheaf d) :=
      isInvertible_lineBundleTensorPow c.chamber.lineBundle d
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
        (TauCeti.tensorPow c.chamber.lineBundle.obj d) :=
      isInvertible_lineBundleTensorPow c.chamber.lineBundle d
    have htwist : ξ ∈ ((Scheme.Modules.pullback i).obj
        (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ))).nonvanishingLocus
        (c.coordinateQuotient.restrict Waff d ⟨j u.1, j.map_mem u.2⟩) := by
      have hhomEq := Scheme.Modules.nonvanishingLocus_hom_app (c.twistingIso d)
        (c.coordinateQuotient.restrict Waff d ⟨j u.1, j.map_mem u.2⟩)
      rw [← hsecEq'] at hhomEq
      exact (Iff.of_eq (congrArg (fun U => ξ ∈ U) hhomEq)).mp hu
    have hrestr : c.coordinateQuotient.restrict Waff d ⟨j u.1, j.map_mem u.2⟩ =
        restrictedProjCoordinateSection ((gradedSymmetricAlgebra Y).obj D).obj i p.left hi
          Waff.1 d t := by
      rw [← htclass]
      exact c.coordinateQuotient.restrict_mk Waff d t
    rw [hrestr] at htwist
    have hξW : ξ ∈ p.left ⁻¹ᵁ Waff.1 :=
      Scheme.Modules.nonvanishingLocus_le _ hu
    have hiξW : i ξ ∈ ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase ⁻¹ᵁ Waff.1 := by
      have h2 : (i ≫ ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase) ξ ∈ Waff.1 := by
        rw [hi]; exact hξW
      exact h2
    set Wsite : Y.AffineZariskiSite := ⟨Waff.1, Waff.2⟩ with hWsite
    obtain ⟨z, hz⟩ : ∃ z, ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f Wsite z =
        i ξ := by
      have hmem2 : i ξ ∈ Scheme.Hom.opensRange
          (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjCover.f Wsite) := by
        rw [← CategoryTheory.CommMon.relativeProjToBase_preimage]
        exact hiξW
      exact (Scheme.Hom.mem_opensRange).mp hmem2
    exact ⟨Wsite, z, hz, d, hd, t, htwt, (bridge Wsite d t z hz).mp htwist⟩
  · rintro ⟨Wsite, z, hz, d, hd, t, htwt, htprime⟩
    set Waff : Y.affineOpens := ⟨Wsite.toOpens, Wsite.property⟩ with hWaff
    obtain ⟨j, _hjinj, hjd⟩ := (c.coordinateChamber r hr).coordinateMap_spec Waff
    obtain ⟨hrange, hseq⟩ := hjd d
    have hmem : (⟨Ideal.Quotient.mk (c.coordinateQuotient.ideal Waff).toIdeal
          (DirectSum.of _ d t),
          TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
            (((gradedSymmetricAlgebra Y).obj D).obj.of_mem_gradedSectionsGrading d t)⟩ :
        (c.coordinateQuotient.ideal Waff).quotientGrading d) ∈
        Set.range (fun s : (c.coordinateChamber r hr).coordinateAlgebra.obj.gradedSectionsGrading
            Waff.1 d =>
          (⟨j s.1, j.map_mem s.2⟩ : (c.coordinateQuotient.ideal Waff).quotientGrading d)) := by
      have h1mem : (⟨Ideal.Quotient.mk (c.coordinateQuotient.ideal Waff).toIdeal
            (DirectSum.of _ d t),
            TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
              (((gradedSymmetricAlgebra Y).obj D).obj.of_mem_gradedSectionsGrading d t)⟩ :
          (c.coordinateQuotient.ideal Waff).quotientGrading d) ∈
          Set.range (fun s : {s : Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, Waff.1) //
              s ∈ weight Waff.1 d ((d : ℤ) * r)} =>
            (⟨Ideal.Quotient.mk (c.coordinateQuotient.ideal Waff).toIdeal
              (DirectSum.of _ d s.1),
              TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
                (((gradedSymmetricAlgebra Y).obj D).obj.of_mem_gradedSectionsGrading d s.1)⟩ :
              (c.coordinateQuotient.ideal Waff).quotientGrading d)) :=
        ⟨⟨t, htwt⟩, rfl⟩
      exact hrange.symm ▸ h1mem
    obtain ⟨u, huclass⟩ := hmem
    dsimp only at huclass
    have hsecEq' : c.chamber.sectionMap r hr Waff d
        ⟨CommMon.gradedSectionsGradedHom (c.coordinateChamber r hr).coordinateMap Waff.1 u.1,
          (CommMon.gradedSectionsGradedHom (c.coordinateChamber r hr).coordinateMap
            Waff.1).map_mem u.2⟩ =
      (c.twistingIso d).hom.app (p.left ⁻¹ᵁ Waff.1)
        (c.coordinateQuotient.restrict Waff d ⟨j u.1, j.map_mem u.2⟩) := hseq u
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (c.chamber.gradedSheaf d) :=
      isInvertible_lineBundleTensorPow c.chamber.lineBundle d
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
        (TauCeti.tensorPow c.chamber.lineBundle.obj d) :=
      isInvertible_lineBundleTensorPow c.chamber.lineBundle d
    have htwist : ξ ∈ ((Scheme.Modules.pullback i).obj
        (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ))).nonvanishingLocus
        (restrictedProjCoordinateSection ((gradedSymmetricAlgebra Y).obj D).obj i p.left hi
          Wsite.toOpens d t) :=
      (bridge Wsite d t z hz).mpr htprime
    have hrestr2 : restrictedProjCoordinateSection ((gradedSymmetricAlgebra Y).obj D).obj i p.left hi
        Wsite.toOpens d t =
      c.coordinateQuotient.restrict Waff d ⟨j u.1, j.map_mem u.2⟩ := by
      rw [huclass]
      exact (c.coordinateQuotient.restrict_mk Waff d t).symm
    rw [hrestr2] at htwist
    have hu2 : ξ ∈ (TauCeti.tensorPow c.chamber.lineBundle.obj d).nonvanishingLocus
        (c.chamber.sectionMap r hr Waff d
          ⟨CommMon.gradedSectionsGradedHom (c.coordinateChamber r hr).coordinateMap Waff.1 u.1,
            (CommMon.gradedSectionsGradedHom (c.coordinateChamber r hr).coordinateMap
              Waff.1).map_mem u.2⟩) := by
      rw [hsecEq']
      have hhomEq := Scheme.Modules.nonvanishingLocus_hom_app (c.twistingIso d)
        (c.coordinateQuotient.restrict Waff d ⟨j u.1, j.map_mem u.2⟩)
      exact (Iff.of_eq (congrArg (fun U => ξ ∈ U) hhomEq)).mpr htwist
    rw [← (c.coordinateChamber r hr).semistableLocus_eq_coordinate]
    simp only [TopologicalSpace.Opens.mem_iSup]
    exact ⟨Waff, d, hd, u, hu2⟩


/-- Membership in the symmetric coordinate weight set unfolds to the graded symmetric
character equation for the action and projection of the product with the group scheme. -/
theorem mem_symmetricCoordinateWeight_iff {S Y : Scheme} {G : Over S} [GrpObj G]
    (y : Y ⟶ S) [ModObj G (Over.mk y)] (D : QuasicoherentSheaf Y)
    (L : CoherentLinearizationGeneral (G := G) y D.obj)
    (W : Y.Opens) (d : ℕ) (χ : Γ(G.left, ⊤))
    (t : Γ(((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj D).obj.X d, W)) :
    t ∈ symmetricCoordinateWeight y D L W d χ ↔
      gradedSymmetricCharacterEquation
        ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk y)))
        ((Over.forget S).map (snd G (Over.mk y))) D L.pullbackIso.hom W d
        (((G ⊗ Over.mk y).left).presheaf.map
          ((((Over.forget S).map (snd G (Over.mk y))) ⁻¹ᵁ W).leTop.op)
          (((Over.forget S).map (fst G (Over.mk y))).appTop χ)) t :=
  Iff.rfl

/-- The graded symmetric character equation unfolds to the symmetric-power character
equation for the corresponding section of the symmetric power. -/
theorem gradedSymmetricCharacterEquation_iff {P Y : Scheme} (a q : P ⟶ Y)
    (D : QuasicoherentSheaf Y)
    (L : (Scheme.Modules.pullback a).obj D.obj ⟶ (Scheme.Modules.pullback q).obj D.obj)
    (W : Y.Opens) (d : ℕ) (c : Γ(P, q ⁻¹ᵁ W))
    (s : Γ(((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj D).obj.X d, W)) :
    gradedSymmetricCharacterEquation a q D L W d c s ↔
      symmetricPowerCharacterEquation a q D.obj L W d c
        ((eqToHom (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X D d)).app W s) :=
  Iff.rfl

/-- The symmetric-power character equation unfolds to the section character equation for
the symmetric-power linearization. -/
theorem symmetricPowerCharacterEquation_iff {P Y : Scheme} (a q : P ⟶ Y) (E : Y.Modules)
    (L : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E)
    (W : Y.Opens) (d : ℕ) (c : Γ(P, q ⁻¹ᵁ W))
    (s : Γ((SheafOfModules.symmetricPower Y.sheaf d).obj E, W)) :
    symmetricPowerCharacterEquation a q E L W d c s ↔
      sectionCharacterEquation a q _ _
        ((Scheme.Modules.pullbackSymmetricPowerComparison a d).app E ≫
          (SheafOfModules.symmetricPower P.sheaf d).map L)
        ((Scheme.Modules.pullbackSymmetricPowerComparison q d).app E) W c s :=
  Iff.rfl

/-- The section character equation unfolds to the existence of the open inclusion and
the character equation on sections. -/
theorem sectionCharacterEquation_iff {P Y : Scheme} (a q : P ⟶ Y)
    (M : Y.Modules) (N : P.Modules)
    (f : (Scheme.Modules.pullback a).obj M ⟶ N)
    (g : (Scheme.Modules.pullback q).obj M ⟶ N)
    (W : Y.Opens) (c : Γ(P, q ⁻¹ᵁ W)) (s : Γ(M, W)) :
    sectionCharacterEquation a q M N f g W c s ↔
      ∃ h : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W,
        f.app (q ⁻¹ᵁ W) (a.pullbackSectionsLE M W (q ⁻¹ᵁ W) h s) =
          c • g.app (q ⁻¹ᵁ W) (q.pullbackSections M W s) :=
  Iff.rfl

end HodgeAtoms
