module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.restrict_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.chamber_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_equation_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.coordinate_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.restriction_twisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.sym_generation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.sym_weight_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.weight_spaces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.coordinate_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.coordinate_chamber
import Hironaka.Scheme.ProjectiveBundle.Proper

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- For an equivariantly embedded scheme with a linearized relatively ample quotient of the source
sheaf, there is a relative GIT chamber with any given nonempty set of twists, and each of its
twists has a coordinate chamber. -/
@[blueprint "HodgeAtoms.exists_embedded_coordinateChambers"]
theorem exists_embedded_coordinateChambers {K : Type} [Field K] [Infinite K] {X Y : Scheme.{0}}
    {x : X ⟶ Spec (.of K)} {y : Y ⟶ Spec (.of K)}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [CompactSpace Y]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk x)]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y) [IsGrothendieckProjective p.left]
    (D : QuasicoherentSheaf Y)
    (hfin : ∀ U : Y.Opens, IsAffineOpen U →
      Module.Finite Γ(Y, U) ((Scheme.Modules.sectionsFunctor U).obj D.obj))
    (L₂ : CoherentLinearizationGeneral
      (G := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) y D.obj)
    (L : InvertibleSheaf X) (ample : IsSheafRelativelyAmple p.left L)
    (lin : CoherentLinearizationGeneral
      (G := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) x L.obj)
    (s : (pullback p.left).obj D.obj ⟶ L.obj)
    (i : X ⟶ ((gradedSymmetricAlgebra Y).obj D).obj.relativeProj) [IsClosedImmersion i]
    (hi : i ≫ ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase = p.left)
    (e : L.obj ≅ (pullback i).obj
      (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf 1))
    (hse : s ≫ e.hom = (pullbackCongr hi).inv.app D.obj ≫
      (pullbackComp i _).inv.app D.obj ≫ (pullback i).map (Stack.relProjDegreeOneQuotient D))
    (twists : Set ℤ) (nonempty : twists.Nonempty) :
    let G := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
    let F := Over.forget (Spec (.of K))
    let A := ((gradedSymmetricAlgebra Y).obj D).obj
    let a := F.map (ModObj.smul (M := G) (X := Over.mk x))
    let q := F.map (snd G (Over.mk x))
    let a₂ := F.map (ModObj.smul (M := G) (X := Over.mk y))
    let q₂ := F.map (snd G (Over.mk y))
    let Gπ := F.map (G ◁ p)
    ∀ (_haq : a₂ = q₂) (_hinv : a ≫ p.left = q ≫ p.left)
      (_hs : ∀ (hjA : a ≫ p.left = Gπ ≫ a₂) (hjQ : Gπ ≫ q₂ = q ≫ p.left),
        (pullback a).map s ≫ lin.pullbackIso.hom =
          ((pullbackComp a p.left).hom.app D.obj ≫ (pullbackCongr hjA).hom.app D.obj ≫
            (pullbackComp Gπ a₂).inv.app D.obj ≫ (pullback Gπ).map L₂.pullbackIso.hom ≫
            (pullbackComp Gπ q₂).hom.app D.obj ≫ (pullbackCongr hjQ).hom.app D.obj ≫
            (pullbackComp q p.left).inv.app D.obj) ≫ (pullback q).map s),
    let t : splitTorusOver (Spec (.of K)) (Fin 1) ≅ TauCeti.SplitTorus.groupScheme K (Fin 1) :=
      splitTorusOverSpecIso K (Fin 1)
    let eX : (splitTorusOver (Spec (.of K)) (Fin 1)).X ≅ G := (Grp.forget _).mapIso t
    haveI : IsMonHom eX.hom := show IsMonHom t.hom.hom.hom from inferInstance
    letI : ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x) :=
      Mod.scalarRestriction eX.hom (Over.mk x)
    letI : ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk y) :=
      Mod.scalarRestriction eX.hom (Over.mk y)
    ∃ chamber : RelativeGitChamber x y p, chamber.twists = twists ∧
      ∃ (Q : RelativeProjCoordinateQuotient A i p.left hi)
        (tw : ∀ d : ℕ, (pullback i).obj (A.relativeProjTwistingSheaf (d : ℤ)) ≅
          chamber.gradedSheaf d),
        ∀ (r : ℤ) (hr : r ∈ chamber.twists),
          Nonempty (RelativeGitCoordinateChamber chamber A i hi Q
            (fun W d b => symmetricCoordinateWeight y D L₂ W d
              (rankOneTorusCharacterOnOpen (𝟙 G.left) ⊤ b)) tw r hr) := by
  intro G F A a q a₂ q₂ Gπ haq hinv hs t eX
  haveI : IsMonHom eX.hom := show IsMonHom t.hom.hom.hom from inferInstance
  letI : ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x) :=
    Mod.scalarRestriction eX.hom (Over.mk x)
  letI : ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk y) :=
    Mod.scalarRestriction eX.hom (Over.mk y)
  have haq' : ModObj.smul (M := G) (X := Over.mk y) = snd G (Over.mk y) := F.map_injective haq
  have hinv' : ModObj.smul (M := G) (X := Over.mk x) ≫ p = snd G (Over.mk x) ≫ p :=
    F.map_injective (by rw [F.map_comp, F.map_comp]; exact hinv)
  have hjA : a ≫ p.left = Gπ ≫ a₂ := by
    rw [hinv, haq]
    change F.map (snd G (Over.mk x) ≫ p) = F.map ((G ◁ p) ≫ snd G (Over.mk y))
    rw [whiskerLeft_snd]
  have hjQ : Gπ ≫ q₂ = q ≫ p.left := by
    change F.map ((G ◁ p) ≫ snd G (Over.mk y)) = F.map (snd G (Over.mk x) ≫ p)
    rw [whiskerLeft_snd]
  have actionY_trivial : ModObj.smul (M := (splitTorusOver (Spec (.of K)) (Fin 1)).X)
      (X := Over.mk y) = snd (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk y) := by
    change (eX.hom ▷ Over.mk y) ≫ ModObj.smul (M := G) (X := Over.mk y) = _
    rw [haq', whiskerRight_snd]
  have p_invariant : ModObj.smul (M := (splitTorusOver (Spec (.of K)) (Fin 1)).X)
        (X := Over.mk x) ≫ p =
      snd (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x) ≫ p := by
    change ((eX.hom ▷ Over.mk x) ≫ ModObj.smul (M := G) (X := Over.mk x)) ≫ p = _
    rw [Category.assoc, hinv', whiskerRight_snd_assoc]
  obtain ⟨lin', htransfer⟩ := CoherentLinearizationGeneral.exists_restrictGroup eX.hom x lin
  obtain ⟨chamber, hL, hlinHEq, htw⟩ := exists_relativeGitChamber x y p actionY_trivial
    p_invariant L ample lin' twists nonempty
  subst hL
  obtain rfl := eq_of_heq hlinHEq
  refine ⟨chamber, htw, ?_⟩
  obtain ⟨Q⟩ := nonempty_relativeProjCoordinateQuotient A i p.left hi
  obtain ⟨tw, hone, hmul, htw1⟩ := exists_restrictedTwistingSheaf_tensorPow_iso
    ((gradedSymmetricAlgebra Y).obj D) (iSup_basicOpen_gradedSymmetricAlgebra_eq_top D) i p.left hi
    chamber.lineBundle.obj e
  refine ⟨Q, tw, fun r hr => ?_⟩
  let k : ((splitTorusOver (Spec (.of K)) (Fin 1)).X ⊗ Over.mk x).left ⟶ (G ⊗ Over.mk x).left :=
    F.map (eX.hom ▷ Over.mk x)
  have hkfst : k ≫ F.map (fst G (Over.mk x)) =
      F.map (fst (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x)) ≫
        (splitTorusOverSpecIso K (Fin 1)).hom.hom.hom.left := by
    change F.map ((eX.hom ▷ Over.mk x) ≫ fst G (Over.mk x)) =
      F.map (fst (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x) ≫ eX.hom)
    rw [whiskerRight_fst]
  have hkq : k ≫ q = F.map (snd (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x)) := by
    change F.map ((eX.hom ▷ Over.mk x) ≫ snd G (Over.mk x)) = _
    rw [whiskerRight_snd]
  have hlin : ∀ (U : X.Opens) (c : Γ((G ⊗ Over.mk x).left, q ⁻¹ᵁ U))
      (z : Γ(chamber.lineBundle.obj, U))
      (hk : F.map (snd (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x)) ⁻¹ᵁ U ≤
        k ⁻¹ᵁ (q ⁻¹ᵁ U)),
      sectionCharacterEquation a q _ _ lin.pullbackIso.hom (𝟙 _) U c z →
        sectionCharacterEquation
          (F.map (ModObj.smul (M := (splitTorusOver (Spec (.of K)) (Fin 1)).X) (X := Over.mk x)))
          (F.map (snd (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x))) _ _
          chamber.linearization.pullbackIso.hom (𝟙 _) U (k.appLE (q ⁻¹ᵁ U) _ hk c) z := by
    refine htransfer (fun a' q' φ => ∀ (U : X.Opens) (c : Γ((G ⊗ Over.mk x).left, q ⁻¹ᵁ U))
      (z : Γ(chamber.lineBundle.obj, U))
      (hk : q' ⁻¹ᵁ U ≤ k ⁻¹ᵁ (q ⁻¹ᵁ U)),
      sectionCharacterEquation a q _ _ lin.pullbackIso.hom (𝟙 _) U c z →
        sectionCharacterEquation a' q' _ _ φ.hom (𝟙 _) U (k.appLE (q ⁻¹ᵁ U) _ hk c) z) ?_
    intro U c z hk h
    have h1 := sectionCharacterEquation_pullback a q _ _ lin.pullbackIso.hom (𝟙 _) U c z k h
    obtain ⟨hle, h2⟩ := (sectionCharacterEquation_iff ..).1 h1
    refine (sectionCharacterEquation_iff ..).2 ⟨hle, ?_⟩
    have h4 : (pullbackComp k q).inv.app chamber.lineBundle.obj ≫
          (pullback k).map (𝟙 ((pullback q).obj chamber.lineBundle.obj)) =
        (pullbackComp k q).inv.app chamber.lineBundle.obj := by
      rw [CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [h4] at h2
    have h3 := congrArg (((pullbackComp k q).hom.app chamber.lineBundle.obj).app
      ((k ≫ q) ⁻¹ᵁ U)) h2
    rw [Scheme.Modules.Hom.app_smul] at h3
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id_app] at h3
    simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h3 ⊢
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom]
    exact h3
  have haH : F.map (ModObj.smul (M := (splitTorusOver (Spec (.of K)) (Fin 1)).X) (X := Over.mk x)) ≫
      p.left = F.map (snd (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x)) ≫ p.left :=
    (F.map_comp _ _).symm.trans ((congrArg F.map p_invariant).trans (F.map_comp _ _))
  have : ∀ d, (chamber.gradedSheaf d).IsQuasicoherent := fun d => by
    letI := isInvertible_lineBundleTensorPow chamber.lineBundle d
    change (TauCeti.tensorPow chamber.lineBundle.obj d).IsQuasicoherent
    infer_instance
  have : IsProper p.left := inferInstance
  have : QuasiCompact p.left := inferInstance
  have : QuasiSeparated p.left := inferInstance
  refine nonempty_relativeGitCoordinateChamber chamber A i hi Q _ tw r hr hone
    (fun W m n b c => hmul W m n b c) ?_ ?_ ?_ ?_
  · intro W d χ b hb
    intro G' pX P a_X q_X π prZ hpre u
    have h := chamber_coordinate_weight chamber D L₂ lin.pullbackIso.hom s i hi e tw haq haH
      hjA hjQ (hs hjA hjQ) k hkfst hkq hlin hse hone hmul htw1 W d χ b hb
    obtain ⟨_, h'⟩ := (sectionCharacterEquation_iff ..).1 h
    rw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h'
    exact h'
  · intro W d χ
    obtain ⟨N, hN⟩ := exists_addSubgroup_symmetricCoordinateWeight y D L₂ haq W.1 d
      (rankOneTorusCharacterOnOpen (𝟙 G.left) ⊤ χ)
    exact (hN 0).1 N.zero_mem
  · intro W d b
    exact exists_finset_sum_symmetricCoordinateWeight y D.obj L₂ haq W d b
  · exact exists_noetherian_degreeOne_generators_gradedSymmetricAlgebra D hfin

end HodgeAtoms
