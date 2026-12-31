module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomStalk

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- A comodule over the group algebra of a monoid `G`, generated as a module by weight vectors
whose weights lie in a set `S`, has zero weight space at every `g` outside `S`. -/
theorem weightSpace_eq_bot_of_span_weightVectors {R : Type} [CommRing R] {G : Type} [Monoid G]
    {V : Type} [AddCommGroup V] [Module R V]
    [TauCeti.Comodule R (MonoidAlgebra R G) V] (S : Set G) (gens : Set V)
    (hgen : Submodule.span R gens = ⊤)
    (hwt : ∀ v ∈ gens, ∃ b ∈ S, v ∈ TauCeti.Comodule.weightSpace R G V b)
    {c : G} (hc : c ∉ S) :
    TauCeti.Comodule.weightSpace R G V c = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have hproj : TauCeti.Comodule.weightProj R G V c v = 0 := by
    have hv' : v ∈ Submodule.span R gens := by rw [hgen]; exact Submodule.mem_top
    refine Submodule.span_induction
      (p := fun x _ => TauCeti.Comodule.weightProj R G V c x = 0)
      ?_ ?_ ?_ ?_ hv'
    · intro x hx
      obtain ⟨b, hbS, hb⟩ := hwt x hx
      exact TauCeti.Comodule.weightProj_of_mem_of_ne (fun h => hc (by simpa [h] using hbS)) hb
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [map_smul, hx, smul_zero]
  have h2 := TauCeti.Comodule.weightProj_of_mem hv
  rw [hproj] at h2
  exact h2.symm

/-- If the composite of the character-`c` inclusion and projection of a weight decomposition of a
linearized sheaf vanishes on every affine open, then the character-`c` projection vanishes on
every affine open. -/
theorem characterWeightSummand_projection_app_eq_zero
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules) (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (c : ℤ)
    (h : ∀ (U : X.Opens) (_hU : IsAffineOpen U) (m : Γ(E, U)),
      Scheme.Modules.Hom.app (D.summand c).ι U (Scheme.Modules.Hom.app (D.projection c) U m) = 0) :
    ∀ (U : X.Opens) (_hU : IsAffineOpen U) (m : Γ(E, U)),
      Scheme.Modules.Hom.app (D.projection c) U m = 0 := by
  intro U hU m
  have hincl : Scheme.Modules.Hom.app (D.summand c).ι U ≫
        Scheme.Modules.Hom.app (D.projection c) U =
      𝟙 Γ((D.summand c).toSheafOfModules, U) :=
    (Scheme.Modules.Hom.comp_app _ _).symm.trans
      ((congrArg (fun φ => Scheme.Modules.Hom.app φ U) (D.inclusion_projection c)).trans
        (Scheme.Modules.Hom.id_app _))
  have hid := congrArg (fun f => (ConcreteCategory.hom f)
      (Scheme.Modules.Hom.app (D.projection c) U m)) hincl
  have hid' : Scheme.Modules.Hom.app (D.projection c) U
      (Scheme.Modules.Hom.app (D.summand c).ι U
        (Scheme.Modules.Hom.app (D.projection c) U m)) =
      Scheme.Modules.Hom.app (D.projection c) U m := by
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hid
  rw [← hid', h U hU m]
  exact map_zero _

/-- If the character-`c` projection of a weight decomposition of a linearized sheaf vanishes on
every affine open, then the character-`c` summand sheaf is zero. -/
theorem characterWeightSummand_isZero
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules) (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (c : ℤ)
    (h : ∀ (U : X.Opens), IsAffineOpen U → ∀ m : Γ(E, U),
      Scheme.Modules.Hom.app (D.projection c) U m = 0) :
    IsZero ((D.summand c).toSheafOfModules) := by
  let F := (D.summand c).toSheafOfModules
  have hproj : D.projection c =
      (HasZeroMorphisms.zero (X := E) (Y := F)).zero := by
    apply Stacks.SheafOfModules.SheafHomStalk.hom_eq_zero_of_app_eq_zero
    intro Z t
    obtain ⟨W⟩ := Z
    have hst : ∀ x ∈ W, ∃ V, ∃ hV : V ≤ W, x ∈ V ∧
        F.val.map (homOfLE hV).op ((D.projection c).val.app (op W) t) =
          F.val.map (homOfLE hV).op (0 : F.val.obj (op W)) := by
      intro x hx
      obtain ⟨V, hVaff, hxV, hVW⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ W from hx)
      refine ⟨V, hVW, hxV, ?_⟩
      rw [map_zero]
      have hnat := ConcreteCategory.congr_hom
        ((D.projection c).val.naturality (homOfLE hVW).op) t
      exact hnat.symm.trans (h V hVaff _)
    exact TopCat.Presheaf.IsSheaf.section_ext (SheafOfModules.isSheaf F) hst
  have hid : 𝟙 ((D.summand c).toSheafOfModules) = 0 := by
    rw [← D.inclusion_projection c, hproj]
    exact CategoryTheory.Limits.comp_zero
  exact (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).2 hid

/-- If the composite of the character-`c` inclusion and projection of a weight decomposition of a
linearized sheaf vanishes over every affine open, then the character-`c` summand sheaf is zero. -/
theorem characterWeightSummand_isZero_of_weight_eq_zero
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules) (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (c : ℤ)
    (h : ∀ (U : X.Opens) (_hU : IsAffineOpen U) (m : Γ(E, U)),
      Scheme.Modules.Hom.app (D.summand c).ι U (Scheme.Modules.Hom.app (D.projection c) U m) = 0) :
    IsZero ((D.summand c).toSheafOfModules) :=
  characterWeightSummand_isZero p E L haq D c
    (characterWeightSummand_projection_app_eq_zero p E L haq D c h)

end HodgeAtoms

