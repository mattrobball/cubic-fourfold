module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2.linearization_restrict_laws
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Stability
import Oka.Algebra.Category.ModuleCat.Sheaf.Generators
import StacksFrontier.AlgebraicGeometry.Modules.SubobjectSubmodule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2.epi_projective_map_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2.orthogonal_projective_images_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_associativity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action.induced_projective_bundle_action_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_equivariance
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

@[expose] public section

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- Each character-weight summand of a coherent linearized module is quasi-coherent and
coherent: the split projection makes it of finite type, and a finite-type subsheaf of a
coherent module is coherent. -/
private theorem characterWeightSummand_isQuasicoherent_and_isCoherent
    {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules)
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) :
    (∀ b : ℤ, ((D.summand b).toSheafOfModules).IsQuasicoherent) ∧
      ∀ b : ℤ, SheafOfModules.IsCoherent ((D.summand b).toSheafOfModules) := by
  haveI : SheafOfModules.IsCoherent E := L.isCoherent
  have hcoh : ∀ b : ℤ, SheafOfModules.IsCoherent ((D.summand b).toSheafOfModules) :=
    fun b => by
      let E' : SheafOfModules X.ringCatSheaf := E
      let Eb : SheafOfModules X.ringCatSheaf := (D.summand b).toSheafOfModules
      let ι' : Eb ⟶ E' := (D.summand b).ι
      let π' : E' ⟶ Eb := D.projection b
      haveI : Epi π' := by
        change Epi (D.projection b)
        exact SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
      haveI : Mono ι' := by
        change Mono (D.summand b).ι
        exact Stacks.AlgebraicGeometry.Scheme.Modules.mono_submodule_ι (D.summand b)
      haveI : E'.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType E
      haveI : Eb.IsFiniteType := SheafOfModules.IsFiniteType.of_epi π'
      exact SheafOfModules.IsCoherent.of_mono ι'
  refine ⟨fun b => ?_, hcoh⟩
  haveI := hcoh b
  exact SheafOfModules.IsCoherent.isQuasicoherent _

/-- Diagonal eigenvalue identity: the linearization transport `T` acts on the pullback of a
section already in the `b`-summand as multiplication by the character function of `b`. -/
private theorem characterWeightDecomposition_T_pullbackSections_incl_apply
    {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules)
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq)
    (b : ℤ) (U : X.Opens) (hU : IsAffineOpen U)
    (t : ((D.summand b).toSheafOfModules).val.obj (Opposite.op U)) :
    L.pullbackIso.hom.app (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackCongr haq).inv.app E).app
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U)
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E U
            (Scheme.Modules.Hom.app (D.summand b).ι U t)))
      = (((G[R] ⊗ Over.mk p).left).presheaf.map
            (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U).leTop.op
            ((show ((G[R] ⊗ Over.mk p).left ⟶ (G[R]).left) from (Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
              ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
                  (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
                (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv
                  (MonoidAlgebra.single (χ b) (1 : R))))) •
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E U
            (Scheme.Modules.Hom.app (D.summand b).ι U t)) := by
  obtain ⟨ρ, κ, hκ1, hκ2, hκ3, -⟩ := D.on_affines
  letI : X.Over (S[R]) := ⟨p⟩
  letI : Module R Γ(E, U) :=
    letI : Module Γ(X, U) (E.val.obj (Opposite.op U)) :=
      (E.val.obj (Opposite.op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (Opposite.op U)).hom
  letI : Module R ((fun U : {U : X.Opens // IsAffineOpen U} =>
      E.val.obj (Opposite.op U.1)) ⟨U, hU⟩) :=
    letI : Module Γ(X, U) (E.val.obj (Opposite.op U)) :=
      (E.val.obj (Opposite.op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (Opposite.op U)).hom
  haveI : TauCeti.Comodule R (H[R]) Γ(E, U) := ρ ⟨U, hU⟩
  have hs_mem : Scheme.Modules.Hom.app (D.summand b).ι U t ∈
      TauCeti.DiagonalizableGroup.weightSpace
        ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (Opposite.op U.1)) ⟨U, hU⟩)
        (CoalgHom.id R (H[R])) (χ b) := by
    have hmem : Scheme.Modules.Hom.app (D.summand b).ι U t ∈
        Set.range (Scheme.Modules.Hom.app (D.summand b).ι U) := ⟨t, rfl⟩
    rw [hκ3 b ⟨U, hU⟩] at hmem
    exact hmem
  have hcoact : (ρ ⟨U, hU⟩).coact (Scheme.Modules.Hom.app (D.summand b).ι U t) =
      Scheme.Modules.Hom.app (D.summand b).ι U t ⊗ₜ[R]
        (MonoidAlgebra.single (χ b) (1 : R) : H[R]) := by
    have h := (@TauCeti.DiagonalizableGroup.mem_weightSpace R _ (H[R]) _ _ _ _
      ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (Opposite.op U.1)) ⟨U, hU⟩)
      _ _ _ (CoalgHom.id R (H[R])) (χ b)
      (Scheme.Modules.Hom.app (D.summand b).ι U t)).mp hs_mem
    simp at h
    exact h
  have step1 : L.pullbackIso.hom.app (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackCongr haq).inv.app E).app
            (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U)
            (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E U
              (Scheme.Modules.Hom.app (D.summand b).ι U t)))
      = κ ⟨U, hU⟩ ((ρ ⟨U, hU⟩).coact (Scheme.Modules.Hom.app (D.summand b).ι U t)) :=
    (hκ2 ⟨U, hU⟩ _).symm
  have step2 : κ ⟨U, hU⟩ ((ρ ⟨U, hU⟩).coact (Scheme.Modules.Hom.app (D.summand b).ι U t)) =
      κ ⟨U, hU⟩ (Scheme.Modules.Hom.app (D.summand b).ι U t ⊗ₜ[R]
        (MonoidAlgebra.single (χ b) (1 : R) : H[R])) :=
    congrArg (κ ⟨U, hU⟩) hcoact
  have step3 : κ ⟨U, hU⟩ (Scheme.Modules.Hom.app (D.summand b).ι U t ⊗ₜ[R]
        (MonoidAlgebra.single (χ b) (1 : R) : H[R])) =
      (((G[R] ⊗ Over.mk p).left).presheaf.map
            (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U).leTop.op
            ((show ((G[R] ⊗ Over.mk p).left ⟶ (G[R]).left) from (Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
              ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
                  (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
                (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv
                  (MonoidAlgebra.single (χ b) (1 : R))))) •
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E U
            (Scheme.Modules.Hom.app (D.summand b).ι U t)) :=
    hκ1 ⟨U, hU⟩ _ _
  exact step1.trans (step2.trans step3)

/-- The unit and cocycle laws for a summand transport map `hom_b` satisfying the
inclusion intertwining `hA`: both laws restrict from `L` by postcomposing with
the split inclusion and cancelling it, using naturality of the pullback coherence
isomorphisms and functoriality of pullback. -/
private theorem characterWeightSummand_hom_unit_cocycle
    {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules)
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq)
    (b : ℤ)
    (a : (Over.forget (S[R])).obj (MonoidalLeftActionStruct.actionObj (G[R]) (Over.mk p)) ⟶
      (Over.forget (S[R])).obj (Over.mk p))
    (q : (Over.forget (S[R])).obj (G[R] ⊗ Over.mk p) ⟶ (Over.forget (S[R])).obj (Over.mk p))
    (ha : a = (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))
    (hq : q = (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (hom_b : (Scheme.Modules.pullback a).obj (D.summand b).toSheafOfModules ⟶
      (Scheme.Modules.pullback q).obj (D.summand b).toSheafOfModules)
    (hA : ((Scheme.Modules.pullback a).map (D.summand b).ι ≫
          (Scheme.Modules.pullbackCongr ha).hom.app E) ≫ L.pullbackIso.hom =
        (hom_b ≫ (Scheme.Modules.pullback q).map (D.summand b).ι) ≫
          (Scheme.Modules.pullbackCongr hq).hom.app E) :
    (∀ (u : (Over.forget (S[R])).obj (Over.mk p) ⟶ (Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)),
      u = (Over.forget (S[R])).map ((λ_ (Over.mk p)).inv ≫ (η[G[R]] ▷ (Over.mk p))) →
      ∀ (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X),
        (Scheme.Modules.pullbackId X).inv.app ((D.summand b).toSheafOfModules) ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app ((D.summand b).toSheafOfModules) ≫
        (Scheme.Modules.pullbackComp u a).inv.app ((D.summand b).toSheafOfModules) ≫
        (Scheme.Modules.pullback u).map hom_b ≫
        (Scheme.Modules.pullbackComp u q).hom.app ((D.summand b).toSheafOfModules) ≫
        (Scheme.Modules.pullbackCongr huq).hom.app ((D.summand b).toSheafOfModules) ≫
        (Scheme.Modules.pullbackId X).hom.app ((D.summand b).toSheafOfModules) =
      𝟙 ((D.summand b).toSheafOfModules)) ∧
    (∀ (m bb r : (Over.forget (S[R])).obj ((G[R] ⊗ G[R]) ⊗ Over.mk p) ⟶
        (Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)),
     m = (Over.forget (S[R])).map (μ[G[R]] ▷ (Over.mk p)) →
     bb = (Over.forget (S[R])).map
       ((α_ (G[R]) (G[R]) (Over.mk p)).hom ≫ (G[R] ◁ ModObj.smul (M := G[R]) (X := Over.mk p))) →
     r = (Over.forget (S[R])).map ((α_ (G[R]) (G[R]) (Over.mk p)).hom ≫
       snd (G[R]) (G[R] ⊗ (Over.mk p))) →
     ∀ (hma : m ≫ a = bb ≫ a) (hbq : bb ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q),
       (Scheme.Modules.pullbackComp m a).inv.app ((D.summand b).toSheafOfModules) ≫
         (Scheme.Modules.pullback m).map hom_b ≫
         (Scheme.Modules.pullbackComp m q).hom.app ((D.summand b).toSheafOfModules) ≫
         (Scheme.Modules.pullbackCongr hmq).hom.app ((D.summand b).toSheafOfModules) =
       (Scheme.Modules.pullbackCongr hma).hom.app ((D.summand b).toSheafOfModules) ≫
         (Scheme.Modules.pullbackComp bb a).inv.app ((D.summand b).toSheafOfModules) ≫
         (Scheme.Modules.pullback bb).map hom_b ≫
         (Scheme.Modules.pullbackComp bb q).hom.app ((D.summand b).toSheafOfModules) ≫
         (Scheme.Modules.pullbackCongr hbq).hom.app ((D.summand b).toSheafOfModules) ≫
         (Scheme.Modules.pullbackComp r a).inv.app ((D.summand b).toSheafOfModules) ≫
         (Scheme.Modules.pullback r).map hom_b ≫
         (Scheme.Modules.pullbackComp r q).hom.app ((D.summand b).toSheafOfModules)) := by
  exact linearization_hom_laws_of_splitMono (G := G[R]) p
    (D.summand b).toSheafOfModules E (D.summand b).ι
    ⟨D.projection b, D.inclusion_projection b⟩ L a q ha hq hom_b hA

/-- If `F` is a left adjoint and `Sigma.desc incl` is an isomorphism, then morphisms
out of `F.obj Y` that agree after each `F.map (incl b)` are equal. -/
private theorem eq_of_comp_eq_map_sigma_incl
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    (F : C ⥤ D) [F.IsLeftAdjoint]
    {β : Type*} (Xfam : β → C) [HasCoproduct Xfam]
    {Y : C} (incl : ∀ b, Xfam b ⟶ Y) (hincl : IsIso (Limits.Sigma.desc incl))
    {Z : D} (f g : F.obj Y ⟶ Z)
    (h : ∀ b, F.map (incl b) ≫ f = F.map (incl b) ≫ g) : f = g := by
  have hFds : IsIso (F.map (Limits.Sigma.desc incl)) :=
    @Functor.map_isIso _ _ _ _ _ _ F _ hincl
  let N := F.map (Limits.Sigma.desc incl)
  have := hFds
  apply (cancel_epi N).mp
  have : PreservesColimitsOfShape (Discrete β) F := inferInstance
  have : PreservesColimit (Discrete.functor Xfam) F := inferInstance
  refine (isColimitOfPreserves F (colimit.isColimit (Discrete.functor Xfam))).hom_ext
    fun j => ?_
  have hleg : F.map (Sigma.ι Xfam j.as) ≫ N = F.map (incl j.as) := by
    calc F.map (Sigma.ι Xfam j.as) ≫ N
        = F.map (Sigma.ι Xfam j.as ≫ Limits.Sigma.desc incl) := (F.map_comp _ _).symm
      _ = F.map (incl j.as) := congrArg F.map (Sigma.ι_comp_desc _ _)
  change F.map (Sigma.ι Xfam j.as) ≫ N ≫ f =
    F.map (Sigma.ι Xfam j.as) ≫ N ≫ g
  simp only [← Category.assoc, hleg]
  exact h j.as

/-- An isomorphism preserving each summand restricts to isomorphisms intertwining
both the inclusions and the projections. -/
private theorem characterWeightSummand_transportIso
    {C : Type*} [Category* C] [HasZeroMorphisms C]
    {D : Type*} [Category* D] [HasZeroMorphisms D]
    (F G : C ⥤ D) [F.IsLeftAdjoint] [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    {β : Type*} (X : β → C) [HasCoproduct X] {Y : C}
    (i : ∀ b, X b ⟶ Y) (π : ∀ b, Y ⟶ X b)
    (hsum : IsIso (Limits.Sigma.desc i)) (hsplit : ∀ b, i b ≫ π b = 𝟙 _)
    (horth : ∀ c b, c ≠ b → i c ≫ π b = 0) (T : F.obj Y ≅ G.obj Y)
    (hstable : ∀ b, (F.map (i b) ≫ T.hom) ≫ G.map (π b ≫ i b) = F.map (i b) ≫ T.hom) :
    ∃ e : ∀ b, F.obj (X b) ≅ G.obj (X b),
      (∀ b, F.map (i b) ≫ T.hom = (e b).hom ≫ G.map (i b)) ∧
      (∀ b, F.map (π b) ≫ (e b).hom = T.hom ≫ G.map (π b)) := by
  let f := fun b => (F.map (i b) ≫ T.hom) ≫ G.map (π b)
  let g := fun b => G.map (i b) ≫ T.inv ≫ F.map (π b)
  have hi : ∀ b, F.map (i b) ≫ T.hom = f b ≫ G.map (i b) := by
    intro b
    dsimp only [f]
    rw [Category.assoc _ (G.map (π b)), ← G.map_comp, hstable]
  have hp : ∀ b, F.map (π b) ≫ f b = T.hom ≫ G.map (π b) := by
    intro b
    apply eq_of_comp_eq_map_sigma_incl F X i hsum
    intro c
    rw [← Category.assoc, ← F.map_comp,
      ← Category.assoc (F.map (i c)) T.hom, hi c,
      Category.assoc (f c) (G.map (i c)), ← G.map_comp]
    by_cases h : c = b
    · subst c
      rw [hsplit, F.map_id, G.map_id, Category.id_comp, Category.comp_id]
    · rw [horth c b h, F.map_zero, G.map_zero, zero_comp, comp_zero]
  have hfg : ∀ b, f b ≫ g b = 𝟙 _ := by
    intro b
    dsimp only [g]
    rw [← Category.assoc, ← hi, Category.assoc, T.hom_inv_id_assoc,
      ← F.map_comp, hsplit, F.map_id]
  have hgf : ∀ b, g b ≫ f b = 𝟙 _ := by
    intro b
    dsimp only [g]
    rw [Category.assoc, Category.assoc, hp, T.inv_hom_id_assoc,
      ← G.map_comp, hsplit, G.map_id]
  exact ⟨fun b => ⟨f b, g b, hfg b, hgf b⟩, hi, hp⟩

/-- Each character-weight summand of a linearized module inherits a coherent
linearization: the transport along `L` restricts to the summand (the summand
sections are eigenvectors, so the transported section stays in the summand),
and the unit and cocycle laws restrict along the split inclusion. -/
private theorem characterWeightSummand_linearizationExists
    {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules)
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) :
    let a := (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))
    let q := (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))
    ∃ Lsub : ∀ b : ℤ, @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p
        inferInstance ((D.summand b).toSheafOfModules),
      (∀ b : ℤ, (Scheme.Modules.pullback a).map (D.summand b).ι ≫ L.pullbackIso.hom =
        (Lsub b).pullbackIso.hom ≫ (Scheme.Modules.pullback q).map (D.summand b).ι) ∧
      (∀ b : ℤ, (Scheme.Modules.pullback a).map (D.projection b) ≫
          (Lsub b).pullbackIso.hom =
        L.pullbackIso.hom ≫ (Scheme.Modules.pullback q).map (D.projection b)) := by
  let a : (G[R] ⊗ Over.mk p).left ⟶ X :=
    (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))
  let q : (G[R] ⊗ Over.mk p).left ⟶ X := (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))
  let F := Scheme.Modules.pullback a
  let G := Scheme.Modules.pullback q
  have : F.IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction a).isLeftAdjoint
  have : G.IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction q).isLeftAdjoint
  have hstable : ∀ b : ℤ, (F.map (D.summand b).ι ≫ L.pullbackIso.hom) ≫
      G.map (D.projection b ≫ (D.summand b).ι) = F.map (D.summand b).ι ≫ L.pullbackIso.hom := by
    intro b
    let e : F ≅ G := Scheme.Modules.pullbackCongr haq
    have : IsIso (e.inv.app (D.summand b).toSheafOfModules) :=
      ⟨e.hom.app _, e.inv_hom_id_app _, e.hom_inv_id_app _⟩
    have hnat : e.inv.app (D.summand b).toSheafOfModules ≫ F.map (D.summand b).ι =
        G.map (D.summand b).ι ≫ e.inv.app E := (e.inv.naturality (D.summand b).ι).symm
    apply (cancel_epi (e.inv.app (D.summand b).toSheafOfModules)).mp
    simp only [← Category.assoc, hnat]
    apply Scheme.Modules.pullback_hom_ext_of_isAffineOpen
    intro U hU t
    have hfix : (D.summand b).ι ≫ (D.projection b ≫ (D.summand b).ι) =
        (D.summand b).ι :=
      (Category.assoc (D.summand b).ι (D.projection b) (D.summand b).ι).symm.trans
        ((congrArg (fun f => f ≫ (D.summand b).ι) (D.inclusion_projection b)).trans
          (Category.id_comp _))
    have hfix_app : Scheme.Modules.Hom.app (D.projection b ≫ (D.summand b).ι) U
          (Scheme.Modules.Hom.app (D.summand b).ι U t) =
        Scheme.Modules.Hom.app (D.summand b).ι U t := by
      have happ := (Scheme.Modules.Hom.comp_app (D.summand b).ι
        (D.projection b ≫ (D.summand b).ι) (U := U)).symm.trans
          (congrArg (fun f => Scheme.Modules.Hom.app f U) hfix)
      exact congrArg (fun g => (ConcreteCategory.hom g) t) happ
    have hL := characterWeightDecomposition_T_pullbackSections_incl_apply p E L haq D b U hU t
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [Scheme.Hom.pullbackSections_naturality q _ U (D.summand b).ι t, hL,
      Scheme.Modules.Hom.app_smul,
      Scheme.Hom.pullbackSections_naturality q E U (D.projection b ≫ (D.summand b).ι),
      hfix_app]
  obtain ⟨e, hi, hp⟩ := characterWeightSummand_transportIso F G
    (fun b => (D.summand b).toSheafOfModules) (fun b => (D.summand b).ι) D.projection
    D.direct_sum D.inclusion_projection D.orthogonal L.pullbackIso hstable
  have hcoh := (characterWeightSummand_isQuasicoherent_and_isCoherent p E L haq D).2
  have hA (b : ℤ) : (F.map (D.summand b).ι ≫ 𝟙 _) ≫ L.pullbackIso.hom =
      ((e b).hom ≫ G.map (D.summand b).ι) ≫ 𝟙 _ := by
    rw [Category.comp_id, Category.comp_id, hi]
  refine ⟨fun b => CoherentLinearizationGeneral.mk (G := G[R]) (p := p)
    (E := (D.summand b).toSheafOfModules) (e b) (hcoh b) ?_ ?_, hi, hp⟩
  · intro a' q' u hua huq
    exact (characterWeightSummand_hom_unit_cocycle p E L haq D b a' q' rfl rfl
      (e b).hom (hA b)).1 u rfl hua huq
  · intro a' q' m bb r hma hbq hmq
    exact (characterWeightSummand_hom_unit_cocycle p E L haq D b a' q' rfl rfl
      (e b).hom (hA b)).2 m bb r rfl rfl rfl hma hbq hmq

/-- A coherent linearization induces a `ModObj` action on the projective
bundle of its module: the action morphism is the pullback lift followed by
the induced projective-bundle action, and the unit and associativity laws
are `projectiveActionUnit` and `projectiveActionAssociativity`. -/
private theorem projectiveBundle_modObj_exists
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (F : X.Modules) (LF : CoherentLinearizationGeneral (G := G) p F) :
    letI : F.IsQuasicoherent :=
      (by
      letI : SheafOfModules.IsCoherent F := LF.isCoherent
      exact SheafOfModules.IsCoherent.isQuasicoherent F)
    ∃ act : ModObj G (Over.mk (F.projectiveBundleπ ≫ p)),
      let P : Over S := Over.mk (F.projectiveBundleπ ≫ p)
      letI : ModObj G P := act
      let πP : P ⟶ Over.mk p := Over.homMk F.projectiveBundleπ rfl
      have hpb : (Over.forget S).map (snd G P) ≫ F.projectiveBundleπ =
          (Over.forget S).map (G ◁ πP) ≫
            (Over.forget S).map (snd G (Over.mk p)) := by
        change (snd G P ≫ πP).left = (((G) ◁ πP) ≫ snd G (Over.mk p)).left
        rw [whiskerLeft_snd]
      (Over.forget S).map (ModObj.smul (M := G) (X := P)) =
        Limits.pullback.lift ((Over.forget S).map (snd G P))
            ((Over.forget S).map (G ◁ πP)) hpb ≫
          inducedProjectiveBundleActionGeneral p F LF := by
  haveI : SheafOfModules.IsCoherent F := LF.isCoherent
  letI : F.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent F
  obtain ⟨_, _, _, _, _, hover, _⟩ :=
    inducedProjectiveBundleActionSpec p F LF.isCoherent LF
  let P : Over S := Over.mk (F.projectiveBundleπ ≫ p)
  let πP : P ⟶ Over.mk p := Over.homMk F.projectiveBundleπ rfl
  have hpb : (Over.forget S).map (snd G P) ≫ F.projectiveBundleπ =
      (Over.forget S).map (G ◁ πP) ≫ (Over.forget S).map (snd G (Over.mk p)) := by
    change (snd G P ≫ πP).left = ((G ◁ πP) ≫ snd G (Over.mk p)).left
    rw [whiskerLeft_snd]
  let act1 : pullback F.projectiveBundleπ
        ((Over.forget S).map (snd G (Over.mk p))) ⟶ F.projectiveBundle :=
    inducedProjectiveBundleActionGeneral p F LF
  let actF : (Over.forget S).obj (G ⊗ P) ⟶ F.projectiveBundle :=
    pullback.lift ((Over.forget S).map (snd G P)) ((Over.forget S).map (G ◁ πP)) hpb ≫ act1
  have hact_over : actF ≫ (F.projectiveBundleπ ≫ p) = (G ⊗ P).hom := by
    calc
      actF ≫ (F.projectiveBundleπ ≫ p)
          = pullback.lift ((Over.forget S).map (snd G P)) ((Over.forget S).map (G ◁ πP)) hpb ≫
              (act1 ≫ F.projectiveBundleπ) ≫ p := by
            simp only [actF, Category.assoc]
      _ = (pullback.lift ((Over.forget S).map (snd G P)) ((Over.forget S).map (G ◁ πP)) hpb ≫
              pullback.snd F.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))) ≫
            ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) ≫ p) := by
            rw [hover]
            simp only [Category.assoc]
      _ = (Over.forget S).map (G ◁ πP) ≫ (G ⊗ Over.mk p).hom := by
            rw [pullback.lift_snd]
            congr 1
            exact Over.w (ModObj.smul (M := G) (X := Over.mk p))
      _ = (G ⊗ P).hom := Over.w (G ◁ πP)
  let smulF : G ⊗ P ⟶ P := Over.homMk actF hact_over
  let uOver : P ⟶ G ⊗ P := (λ_ P).inv ≫ (η[G] ▷ P)
  let uX : X ⟶ (Over.forget S).obj (G ⊗ Over.mk p) :=
    (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p))
  have huqX : uX ≫ (Over.forget S).map (snd G (Over.mk p)) = 𝟙 X := by
    change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
        snd G (Over.mk p)).left) = 𝟙 X
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  have hu_fst : uOver.left ≫ (snd G P).left = 𝟙 F.projectiveBundle := by
    change ((((λ_ P).inv ≫ (η[G] ▷ P)) ≫ snd G P).left) = 𝟙 F.projectiveBundle
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  have hu_snd : uOver.left ≫ (G ◁ πP).left = F.projectiveBundleπ ≫ uX := by
    have hOver : uOver ≫ (G ◁ πP) =
        πP ≫ ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) := by
      calc
        uOver ≫ (G ◁ πP)
            = (λ_ P).inv ≫ ((η[G] ▷ P) ≫ (G ◁ πP)) := by
              change ((λ_ P).inv ≫ (η[G] ▷ P)) ≫ (G ◁ πP) = _
              rw [Category.assoc]
        _ = (λ_ P).inv ≫ ((𝟙_ (Over S) ◁ πP) ≫ (η[G] ▷ Over.mk p)) := by
              rw [whisker_exchange]
        _ = ((λ_ P).inv ≫ ((𝟙_ (Over S) ◁ πP))) ≫ (η[G] ▷ Over.mk p) := by
              rw [Category.assoc]
        _ = (πP ≫ (λ_ (Over.mk p)).inv) ≫ (η[G] ▷ Over.mk p) := by
              rw [leftUnitor_inv_naturality]
        _ = πP ≫ ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) := by
              rw [Category.assoc]
    exact congrArg (fun f => f.left) hOver
  have hkey : uOver.left ≫
        pullback.lift ((Over.forget S).map (snd G P)) ((Over.forget S).map (G ◁ πP)) hpb =
      pullback.lift (𝟙 F.projectiveBundle) (F.projectiveBundleπ ≫ uX)
        (by rw [Category.id_comp, Category.assoc, huqX, Category.comp_id]) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      exact hu_fst
    · simp only [Category.assoc, pullback.lift_snd]
      exact hu_snd
  have hone : (λ_ P).inv ≫ (η[G] ▷ P) ≫ smulF = 𝟙 P := by
    apply (Over.forget S).map_injective
    change uOver.left ≫ actF = 𝟙 F.projectiveBundle
    calc
      uOver.left ≫ actF
          = (uOver.left ≫ pullback.lift ((Over.forget S).map (snd G P))
                ((Over.forget S).map (G ◁ πP)) hpb) ≫ act1 := by
            rw [Category.assoc]
      _ = pullback.lift (𝟙 F.projectiveBundle) (F.projectiveBundleπ ≫ uX)
              (by rw [Category.id_comp, Category.assoc, huqX, Category.comp_id]) ≫ act1 := by
            rw [hkey]
      _ = 𝟙 F.projectiveBundle :=
            projectiveActionUnit p F LF.isCoherent LF LF.unit
  let act : ModObj G P :=
    { smul := smulF
      one_smul := by
        show (η[G] ▷ P) ≫ smulF = (λ_ P).hom
        apply (cancel_epi (λ_ P).inv).mp
        rw [Iso.inv_hom_id]
        exact hone
      mul_smul := projectiveActionAssociativity p F LF.isCoherent LF }
  letI : ModObj G P := act
  have hlin : (Over.forget S).map (ModObj.smul (M := G) (X := P)) =
      pullback.lift ((Over.forget S).map (snd G P)) ((Over.forget S).map (G ◁ πP)) hpb ≫
        inducedProjectiveBundleActionGeneral p F LF := rfl
  exact ⟨act, hlin⟩

/-- Equivariance of a character-summand projective-bundle embedding: the embedding
`P(E_b) → P(E)` induced by the split projection is a morphism of module objects for
the projective-bundle actions induced by `L` and by the transported linearization
`Lsub`, given the inclusion intertwining and the action equations for the two
linearizations. -/
private theorem characterWeightSummand_emb_isModHom
    {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq)
    (b : ℤ) [((D.summand b).toSheafOfModules).IsQuasicoherent]
    [Epi ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)]
    (Lsub : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p
      inferInstance ((D.summand b).toSheafOfModules))
    (actE : ModObj (G[R]) (Over.mk (E.projectiveBundleπ ≫ p)))
    (actSub : ModObj (G[R]) (Over.mk
      ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p)))
    (hpbE : (Over.forget (S[R])).map (snd (G[R]) (Over.mk (E.projectiveBundleπ ≫ p))) ≫
        E.projectiveBundleπ =
      (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk E.projectiveBundleπ rfl : Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p)) ≫
        (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (hactE : letI : ModObj (G[R]) (Over.mk (E.projectiveBundleπ ≫ p)) := actE;
      (Over.forget (S[R])).map (ModObj.smul (M := G[R])
          (X := Over.mk (E.projectiveBundleπ ≫ p))) =
        Limits.pullback.lift
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk (E.projectiveBundleπ ≫ p))))
          ((Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk E.projectiveBundleπ rfl : Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p))) hpbE ≫
          inducedProjectiveBundleActionGeneral p E L)
    (hpbB : (Over.forget (S[R])).map (snd (G[R])
          (Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p))) ≫
        (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) =
      (Over.forget (S[R])).map
          ((G[R]) ◁ (Over.homMk (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl : Over.mk (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules) ≫ p) ⟶ Over.mk p)) ≫
        (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (hactSub : letI : ModObj (G[R]) (Over.mk
          ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p)) := actSub;
      (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk
          ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p))) =
        Limits.pullback.lift
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk
            ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p))))
          ((Over.forget (S[R])).map
            ((G[R]) ◁ (Over.homMk (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl : Over.mk (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules) ≫ p) ⟶ Over.mk p))) hpbB ≫
          inducedProjectiveBundleActionGeneral p ((D.summand b).toSheafOfModules) Lsub)
    (hπ : Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫ E.projectiveBundleπ =
      (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)))
    (hIntι : (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map
            (D.summand b).ι ≫ L.pullbackIso.hom =
        Lsub.pullbackIso.hom ≫ (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.summand b).ι) :
    letI : ModObj (G[R]) (Over.mk (E.projectiveBundleπ ≫ p)) := actE
    letI : ModObj (G[R]) (Over.mk
        ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p)) := actSub
    IsModHom (G[R]) ((Over.homMk (Scheme.Modules.projectiveBundleMap (𝟙 X) E
      ((D.summand b).toSheafOfModules)
      ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
      (by dsimp; rw [← Category.assoc, hπ]) :
      Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
        Over.mk (E.projectiveBundleπ ≫ p))) := by
  letI : ModObj (G[R]) (Over.mk (E.projectiveBundleπ ≫ p)) := actE
  letI : ModObj (G[R]) (Over.mk
      ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p)) := actSub
  haveI : Epi (D.projection b) :=
    SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
  have hcompιπ : (Scheme.Modules.pullback
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.summand b).ι ≫
      (Scheme.Modules.pullback
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b) =
      𝟙 ((Scheme.Modules.pullback
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj
        ((D.summand b).toSheafOfModules)) := by
    calc (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.summand b).ι ≫
        (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)
        = (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map ((D.summand b).ι ≫ D.projection b) :=
        ((Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map_comp (D.summand b).ι (D.projection b)).symm
      _ = (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (𝟙 ((D.summand b).toSheafOfModules)) :=
        congrArg _ (D.inclusion_projection b)
      _ = 𝟙 ((Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) :=
        (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map_id _
  haveI : (Scheme.Modules.pullback ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).isLeftAdjoint
  haveI : (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).isLeftAdjoint
  haveI : (Scheme.Modules.pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).isLeftAdjoint
  haveI : (Scheme.Modules.pullback (𝟙 X)).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).isLeftAdjoint
  haveI : Mono ((Scheme.Modules.pullback
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.summand b).ι) :=
    SplitMono.mono ⟨(Scheme.Modules.pullback
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b), hcompιπ⟩
  haveI : Epi ((Scheme.Modules.pullback
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) :=
    SplitEpi.epi ⟨(Scheme.Modules.pullback
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.summand b).ι, hcompιπ⟩
  obtain ⟨LsubAll, hIntAll, hπAll⟩ := characterWeightSummand_linearizationExists p E L haq D
  have hLsubEq : Lsub.pullbackIso.hom = (LsubAll b).pullbackIso.hom := by
    apply (cancel_mono ((Scheme.Modules.pullback
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.summand b).ι)).mp
    exact hIntι.symm.trans (hIntAll b)
  have hIntπ : (Scheme.Modules.pullback
        ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map
          (D.projection b) ≫ Lsub.pullbackIso.hom =
      L.pullbackIso.hom ≫ (Scheme.Modules.pullback
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b) := by
    rw [hLsubEq]
    exact hπAll b
  have congr_trans : ∀ {W X : Scheme} {f g h : W ⟶ X} (h1 : f = g) (h2 : g = h)
      (M : X.Modules),
      (Scheme.Modules.pullbackCongr h1).hom.app M ≫
        (Scheme.Modules.pullbackCongr h2).hom.app M =
      (Scheme.Modules.pullbackCongr (h1.trans h2)).hom.app M := by
    intro W X f g h h1 h2 M
    subst h1
    subst h2
    simp [Scheme.Modules.pullbackCongr]
  have congr_proof_irrel : ∀ {W X : Scheme} {f g : W ⟶ X} (h1 h2 : f = g)
      (M : X.Modules),
      (Scheme.Modules.pullbackCongr h1).hom.app M =
      (Scheme.Modules.pullbackCongr h2).hom.app M := by
    intro W X f g h1 h2 M
    cases h1
    cases h2
    rfl
  have hI1all : ∀ {X Y : Scheme} (f : Y ⟶ X) (M : X.Modules),
      (Scheme.Modules.pullbackComp f (𝟙 X)).inv.app M ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId X).hom.app M) =
      (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app M := by
    intro X Y f M
    have pg := NatTrans.congr_app (Scheme.Modules.pseudofunctor_left_unitality f) M
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      Functor.comp_obj, eqToHom_app] at pg
    simpa [Scheme.Modules.pullbackCongr] using pg
  have hI2all : ∀ {W X : Scheme} (f : W ⟶ X) (M : X.Modules),
      (Scheme.Modules.pullbackComp (𝟙 W) f).inv.app M ≫
        (Scheme.Modules.pullbackId W).hom.app ((Scheme.Modules.pullback f).obj M) =
      (Scheme.Modules.pullbackCongr (Category.id_comp f)).hom.app M := by
    intro W X f M
    have pg := NatTrans.congr_app (Scheme.Modules.pseudofunctor_right_unitality f) M
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at pg
    simp only [Functor.comp_obj, eqToHom_app] at pg
    simpa [Scheme.Modules.pullbackCongr] using pg
  obtain ⟨hqE, eE, heEπ, heEchart, hactEqE⟩ :=
    inducedProjectiveBundleActionGeneral_comparison_eq p E L
  obtain ⟨hqEb, eEb, heEbπ, heEbchart, hactEqEb⟩ :=
    inducedProjectiveBundleActionGeneral_comparison_eq p
      ((D.summand b).toSheafOfModules) Lsub
  haveI : ((Scheme.Modules.pullback
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E).IsQuasicoherent := hqE
  haveI : ((Scheme.Modules.pullback
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj
        ((D.summand b).toSheafOfModules)).IsQuasicoherent := hqEb
  have heEfst : eE.hom ≫ Limits.pullback.fst E.projectiveBundleπ
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) =
      Scheme.Modules.projectiveBundleMap
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) E
        ((Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)
        (𝟙 ((Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)) :=
    canonicalProjectiveBaseChange_hom_fst _ E hqE eE heEchart
  have heEbfst : eEb.hom ≫ Limits.pullback.fst
        (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules))
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) =
      Scheme.Modules.projectiveBundleMap
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
        ((D.summand b).toSheafOfModules)
        ((Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj
          ((D.summand b).toSheafOfModules))
        (𝟙 ((Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj
          ((D.summand b).toSheafOfModules))) :=
    canonicalProjectiveBaseChange_hom_fst _ ((D.summand b).toSheafOfModules) hqEb eEb heEbchart
  haveI : Epi ((Scheme.Modules.pullbackId
        ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app
      ((Scheme.Modules.pullback
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫
    (Scheme.Modules.pullback
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) :=
    epi_comp _ _
  set Pm : Limits.pullback (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules))
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⟶
      Limits.pullback E.projectiveBundleπ
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) :=
    Limits.pullback.map (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules))
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) E.projectiveBundleπ
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
      (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
      (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) (𝟙 X)
      (by rw [Category.comp_id]; exact hπ.symm)
      (by rw [Category.comp_id, Category.id_comp]) with hPmdef
  have hPmFst : Pm ≫ Limits.pullback.fst E.projectiveBundleπ
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) =
      Limits.pullback.fst (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules))
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ≫
      Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := by
    rw [hPmdef, Limits.pullback.map, Limits.pullback.lift_fst]
  have hPmSnd : Pm ≫ Limits.pullback.snd E.projectiveBundleπ
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) =
      Limits.pullback.snd (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules))
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ≫
      𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)) := by
    rw [hPmdef, Limits.pullback.map, Limits.pullback.lift_snd]
  have hNat : eEb.hom ≫ Pm =
      Scheme.Modules.projectiveBundleMap
        (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))
        ((Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)
        ((Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj
          ((D.summand b).toSheafOfModules))
        ((Scheme.Modules.pullbackId
          ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app
          ((Scheme.Modules.pullback
            ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫
        (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) ≫
      eE.hom := by
    have hfg : (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)) ≫ ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))) = (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ≫ 𝟙 X) :=
      (Category.id_comp _).trans (Category.comp_id _).symm
    have hLmod : ((Scheme.Modules.pullbackComp ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) (𝟙 X)).inv.app E ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫ 𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules))) =
        (Scheme.Modules.pullbackCongr (Category.comp_id ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))))).hom.app E ≫ ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) := by
      calc ((Scheme.Modules.pullbackComp ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) (𝟙 X)).inv.app E ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫ 𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)))
          = ((Scheme.Modules.pullbackComp ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) (𝟙 X)).inv.app E ≫
            (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map ((Scheme.Modules.pullbackId X).hom.app E)) ≫
            ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) := by
            rw [(Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map_comp
              ((Scheme.Modules.pullbackId X).hom.app E) (D.projection b)]
            simp only [← Category.assoc, Category.comp_id]
        _ = (Scheme.Modules.pullbackCongr (Category.comp_id ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))))).hom.app E ≫ ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) := by
            exact congrArg (fun t => t ≫ ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))) (hI1all ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) E)
    have hRmod : ((Scheme.Modules.pullbackComp (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).inv.app E ≫ (Scheme.Modules.pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map (𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)) ≫ ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))) =
        (Scheme.Modules.pullbackCongr (Category.id_comp ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))))).hom.app E ≫ ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) := by
      calc ((Scheme.Modules.pullbackComp (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).inv.app E ≫ (Scheme.Modules.pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map (𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)) ≫ ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)))
          = (Scheme.Modules.pullbackComp (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).inv.app E ≫
            (Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) := by
            simp only [(Scheme.Modules.pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map_id, Category.comp_id,
              Category.id_comp, Category.assoc]
            exact congrArg (fun t => (Scheme.Modules.pullbackComp (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).inv.app E ≫ t) (Category.id_comp ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))))
        _ = (Scheme.Modules.pullbackCongr (Category.id_comp ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))))).hom.app E ≫ ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) := by
            simp only [← Category.assoc]
            exact congrArg (fun t => t ≫ ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))) (hI2all ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) E)
    have hmod : (Scheme.Modules.pullbackCongr hfg).hom.app E ≫ ((Scheme.Modules.pullbackComp ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) (𝟙 X)).inv.app E ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫ 𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules))) = ((Scheme.Modules.pullbackComp (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).inv.app E ≫ (Scheme.Modules.pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map (𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)) ≫ ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))) := by
      rw [hLmod, hRmod, ← Category.assoc ((Scheme.Modules.pullbackCongr hfg).hom.app E)
        ((Scheme.Modules.pullbackCongr (Category.comp_id ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))))).hom.app E), congr_trans,
        congr_proof_irrel (hfg.trans (Category.comp_id ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))))) (Category.id_comp ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))) E]
    haveI : (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_isLeftAdjoint _
    haveI : Epi ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)) :=
      Functor.map_epi _ _
    haveI : Epi ((Scheme.Modules.pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map
        (𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E))) :=
      Functor.map_epi _ _
    haveI : Epi ((Scheme.Modules.pullbackComp ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) (𝟙 X)).inv.app E ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫ 𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules))) := epi_comp _ _
    haveI : Epi ((Scheme.Modules.pullbackComp (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).inv.app E ≫ (Scheme.Modules.pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map (𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)) ≫ ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))) := epi_comp _ _
    apply Limits.pullback.hom_ext
    · calc (eEb.hom ≫ Pm) ≫ Limits.pullback.fst E.projectiveBundleπ ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
          = eEb.hom ≫ Limits.pullback.fst (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ≫ Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules) ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := by
            rw [Category.assoc, hPmFst]
        _ = Scheme.Modules.projectiveBundleMap ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ((D.summand b).toSheafOfModules) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) (𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules))) ≫ Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules) ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := by
            rw [← Category.assoc eEb.hom _ _, heEbfst]
        _ = Scheme.Modules.projectiveBundleMap (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ≫ 𝟙 X) E ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) ((Scheme.Modules.pullbackComp ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) (𝟙 X)).inv.app E ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫ 𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules))) :=
            projectiveBundleMap_comp_pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) (𝟙 X) E ((D.summand b).toSheafOfModules) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) (𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)))
        _ = Scheme.Modules.projectiveBundleMap (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)) ≫ ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))) E ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) ((Scheme.Modules.pullbackComp (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).inv.app E ≫ (Scheme.Modules.pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map (𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)) ≫ ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))) :=
            projectiveBundleMap_congr_pullback hfg _ _ hmod
        _ = Scheme.Modules.projectiveBundleMap (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) ≫ Scheme.Modules.projectiveBundleMap ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) E ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) (𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)) :=
            (projectiveBundleMap_comp_pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) E ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) (𝟙 ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)) ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))).symm
        _ = (Scheme.Modules.projectiveBundleMap (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) ≫ eE.hom) ≫ Limits.pullback.fst E.projectiveBundleπ ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) := by
            rw [Category.assoc, heEfst]
    · calc (eEb.hom ≫ Pm) ≫ Limits.pullback.snd E.projectiveBundleπ ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
          = eEb.hom ≫ Limits.pullback.snd (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ≫ 𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)) := by
            rw [Category.assoc, hPmSnd]
        _ = Scheme.Modules.projectiveBundleπ ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) := by
            rw [← Category.assoc eEb.hom _ (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))), heEbπ, Category.comp_id]
        _ = Scheme.Modules.projectiveBundleMap (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) ≫ Scheme.Modules.projectiveBundleπ ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) := by
            rw [Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)),
              Category.comp_id]
        _ = (Scheme.Modules.projectiveBundleMap (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj ((D.summand b).toSheafOfModules)) ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫ (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) ≫ eE.hom) ≫ Limits.pullback.snd E.projectiveBundleπ ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) := by
            rw [Category.assoc, heEπ]
  have hStar : inducedProjectiveBundleActionGeneral p
        ((D.summand b).toSheafOfModules) Lsub ≫
      Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) =
      Pm ≫ inducedProjectiveBundleActionGeneral p E L := by
    have hfg' : (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)) ≫
          (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) =
        ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) ≫ 𝟙 X) := by
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    have hM1 : (Scheme.Modules.pullbackComp
          ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) (𝟙 X)).inv.app E ≫
        (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map
          ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫
        Lsub.pullbackIso.hom =
      (Scheme.Modules.pullbackCongr (Category.comp_id
        ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))))).hom.app E ≫
        L.pullbackIso.hom ≫ (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b) := by
      calc (Scheme.Modules.pullbackComp
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) (𝟙 X)).inv.app E ≫
          (Scheme.Modules.pullback
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫
          Lsub.pullbackIso.hom
          = ((Scheme.Modules.pullbackComp
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) (𝟙 X)).inv.app E ≫
            (Scheme.Modules.pullback
              ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map
              ((Scheme.Modules.pullbackId X).hom.app E)) ≫
            (Scheme.Modules.pullback
              ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map
              (D.projection b) ≫ Lsub.pullbackIso.hom := by
            rw [(Scheme.Modules.pullback
              ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map_comp ((Scheme.Modules.pullbackId X).hom.app E) (D.projection b)]
            simp only [← Category.assoc]
        _ = (Scheme.Modules.pullbackCongr (Category.comp_id
              ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))))).hom.app E ≫
            (Scheme.Modules.pullback
              ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map
              (D.projection b) ≫ Lsub.pullbackIso.hom := by
            rw [hI1all _ E]
        _ = (Scheme.Modules.pullbackCongr (Category.comp_id
              ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))))).hom.app E ≫
            L.pullbackIso.hom ≫ (Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b) := by
            rw [hIntπ]
    have hM2 : (Scheme.Modules.pullbackComp
          (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))
          ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).inv.app E ≫
        (Scheme.Modules.pullback
          (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map L.pullbackIso.hom ≫
        ((Scheme.Modules.pullbackId
          ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app
          ((Scheme.Modules.pullback
            ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫
        (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) =
      (Scheme.Modules.pullbackCongr (Category.id_comp
        ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))))).hom.app E ≫
        L.pullbackIso.hom ≫ (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b) := by
      calc (Scheme.Modules.pullbackComp
            (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).inv.app E ≫
          (Scheme.Modules.pullback
            (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map L.pullbackIso.hom ≫
          ((Scheme.Modules.pullbackId
            ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app
            ((Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫
          (Scheme.Modules.pullback
            ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))
          = (Scheme.Modules.pullbackComp
            (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).inv.app E ≫
            ((Scheme.Modules.pullback
              (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map L.pullbackIso.hom ≫
            (Scheme.Modules.pullbackId
              ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app
              ((Scheme.Modules.pullback
                ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)) ≫
            (Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b) := by
            simp only [Category.assoc]
        _ = (Scheme.Modules.pullbackComp
            (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).inv.app E ≫
            ((Scheme.Modules.pullbackId
              ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app
              ((Scheme.Modules.pullback
                ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).obj E) ≫
            L.pullbackIso.hom) ≫
            (Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b) := by
            rw [(Scheme.Modules.pullbackId
              ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.naturality L.pullbackIso.hom]
            simp only [Functor.id_map]
        _ = (Scheme.Modules.pullbackCongr (Category.id_comp
              ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))))).hom.app E ≫
            L.pullbackIso.hom ≫ (Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b) := by
            have hI2a := hI2all ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) E
            simp only [← Category.assoc]
            exact congrArg (fun t => (t ≫ L.pullbackIso.hom) ≫
              (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) hI2a
    have hmod' : (Scheme.Modules.pullbackCongr hfg').hom.app E ≫
        ((Scheme.Modules.pullbackComp
          ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) (𝟙 X)).inv.app E ≫
        (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map
          ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫
        Lsub.pullbackIso.hom) =
      (Scheme.Modules.pullbackComp
          (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))
          ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).inv.app E ≫
        (Scheme.Modules.pullback
          (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map L.pullbackIso.hom ≫
        ((Scheme.Modules.pullbackId
          ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app
          ((Scheme.Modules.pullback
            ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫
        (Scheme.Modules.pullback
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) := by
      rw [hM1, hM2, ← Category.assoc ((Scheme.Modules.pullbackCongr hfg').hom.app E)
        ((Scheme.Modules.pullbackCongr (Category.comp_id
          ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))))).hom.app E),
        congr_trans,
        congr_proof_irrel (hfg'.trans (Category.comp_id
          ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))))
          (Category.id_comp
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))) E]
    haveI : (Scheme.Modules.pullback ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_isLeftAdjoint _
    haveI : (Scheme.Modules.pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_isLeftAdjoint _
    haveI : Epi ((Scheme.Modules.pullback ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)) :=
      Functor.map_epi _ _
    haveI : Epi ((Scheme.Modules.pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map L.pullbackIso.hom) :=
      Functor.map_epi _ _
    haveI : Epi ((Scheme.Modules.pullbackComp ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) (𝟙 X)).inv.app E ≫
        (Scheme.Modules.pullback ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map
          ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫
        Lsub.pullbackIso.hom) := epi_comp _ _
    haveI : Epi ((Scheme.Modules.pullbackComp (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))) ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).inv.app E ≫
        (Scheme.Modules.pullback (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map L.pullbackIso.hom ≫
        ((Scheme.Modules.pullbackId ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app
          ((Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫
        (Scheme.Modules.pullback ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))) := epi_comp _ _
    apply (cancel_epi eEb.hom).mp
    calc eEb.hom ≫ (inducedProjectiveBundleActionGeneral p
          ((D.summand b).toSheafOfModules) Lsub ≫
        Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
          ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
        = Scheme.Modules.projectiveBundleMap
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))
            ((D.summand b).toSheafOfModules)
            ((Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj
              ((D.summand b).toSheafOfModules)) Lsub.pullbackIso.hom ≫
          Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := by
          rw [hactEqEb]
          simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      _ = Scheme.Modules.projectiveBundleMap
          ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) ≫ 𝟙 X) E
          ((Scheme.Modules.pullback
            ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj
            ((D.summand b).toSheafOfModules))
          ((Scheme.Modules.pullbackComp
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) (𝟙 X)).inv.app E ≫
          (Scheme.Modules.pullback
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).map
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫
          Lsub.pullbackIso.hom) :=
          projectiveBundleMap_comp_pullback _ (𝟙 X) E ((D.summand b).toSheafOfModules)
            ((Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj
              ((D.summand b).toSheafOfModules))
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) Lsub.pullbackIso.hom
      _ = Scheme.Modules.projectiveBundleMap
          (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)) ≫
            (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) E
          ((Scheme.Modules.pullback
            ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj
            ((D.summand b).toSheafOfModules))
          ((Scheme.Modules.pullbackComp
            (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))).inv.app E ≫
          (Scheme.Modules.pullback
            (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))).map L.pullbackIso.hom ≫
          ((Scheme.Modules.pullbackId
            ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app
            ((Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫
          (Scheme.Modules.pullback
            ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))) :=
          projectiveBundleMap_congr_pullback hfg' _ _ hmod'
      _ = Scheme.Modules.projectiveBundleMap
            (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))
            ((Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)
            ((Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj
              ((D.summand b).toSheafOfModules))
            ((Scheme.Modules.pullbackId
              ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app
              ((Scheme.Modules.pullback
                ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫
            (Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b)) ≫
          Scheme.Modules.projectiveBundleMap
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) E
            ((Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)
            L.pullbackIso.hom :=
          (projectiveBundleMap_comp_pullback
            (𝟙 ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p)))
            ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))) E
            ((Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E)
            ((Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj
              ((D.summand b).toSheafOfModules)) L.pullbackIso.hom
            ((Scheme.Modules.pullbackId
              ((Over.forget (S[R])).obj (G[R] ⊗ Over.mk p))).hom.app
              ((Scheme.Modules.pullback
                ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).obj E) ≫
            (Scheme.Modules.pullback
              ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))).map (D.projection b))).symm
      _ = eEb.hom ≫ (Pm ≫ inducedProjectiveBundleActionGeneral p E L) := by
          rw [hactEqE, ← Category.assoc eEb.hom Pm _, hNat, Category.assoc _ eE.hom _]
          simp only [Iso.hom_inv_id_assoc]
  have hcompEmb : (Over.homMk
        (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
          ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
        (by dsimp; rw [← Category.assoc, hπ]) :
        Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
          Over.mk (E.projectiveBundleπ ≫ p)) ≫
      (Over.homMk E.projectiveBundleπ rfl : Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p) =
      (Over.homMk (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl :
        Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
          Over.mk p) := by
    apply (Over.forget (S[R])).map_injective
    change Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫ E.projectiveBundleπ =
      (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules))
    exact hπ
  have hUlt : (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
        (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
          ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
        (by dsimp; rw [← Category.assoc, hπ]) :
        Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
          Over.mk (E.projectiveBundleπ ≫ p))) ≫
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk (E.projectiveBundleπ ≫ p))) =
    (Over.forget (S[R])).map (snd (G[R]) (Over.mk
      ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p))) ≫
    Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
      ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := by
    calc (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
          (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
          (by dsimp; rw [← Category.assoc, hπ]) :
          Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
            Over.mk (E.projectiveBundleπ ≫ p))) ≫
        (Over.forget (S[R])).map (snd (G[R]) (Over.mk (E.projectiveBundleπ ≫ p)))
        = (Over.forget (S[R])).map (((G[R]) ◁ (Over.homMk
          (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
          (by dsimp; rw [← Category.assoc, hπ]) :
          Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
            Over.mk (E.projectiveBundleπ ≫ p))) ≫ snd (G[R]) (Over.mk (E.projectiveBundleπ ≫ p))) :=
          (Functor.map_comp _ _ _).symm
      _ = (Over.forget (S[R])).map (snd (G[R]) (Over.mk
            ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p)) ≫
          (Over.homMk
            (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
              ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
            (by dsimp; rw [← Category.assoc, hπ]) :
            Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
              Over.mk (E.projectiveBundleπ ≫ p))) :=
          congrArg _ (whiskerLeft_snd (G[R]) _)
      _ = (Over.forget (S[R])).map (snd (G[R]) (Over.mk
            ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p))) ≫
          Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := by
          rw [Functor.map_comp]
          rfl
  have hUlt2 : (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
        (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
          ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
        (by dsimp; rw [← Category.assoc, hπ]) :
        Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
          Over.mk (E.projectiveBundleπ ≫ p))) ≫
      (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk E.projectiveBundleπ rfl :
        Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p)) =
    (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
      (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl :
      Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
        Over.mk p)) := by
    calc (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
          (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
          (by dsimp; rw [← Category.assoc, hπ]) :
          Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
            Over.mk (E.projectiveBundleπ ≫ p))) ≫
        (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk E.projectiveBundleπ rfl :
          Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p))
        = (Over.forget (S[R])).map (((G[R]) ◁ (Over.homMk
          (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
          (by dsimp; rw [← Category.assoc, hπ]) :
          Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
            Over.mk (E.projectiveBundleπ ≫ p))) ≫
          ((G[R]) ◁ (Over.homMk E.projectiveBundleπ rfl :
            Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p))) :=
          (Functor.map_comp _ _ _).symm
      _ = (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
          (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl :
          Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
            Over.mk p)) := by
          rw [← MonoidalCategory.whiskerLeft_comp, hcompEmb]
  have hlift : (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
        (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
          ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
        (by dsimp; rw [← Category.assoc, hπ]) :
        Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
          Over.mk (E.projectiveBundleπ ≫ p))) ≫
      Limits.pullback.lift
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk (E.projectiveBundleπ ≫ p))))
        ((Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk E.projectiveBundleπ rfl :
          Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p))) hpbE =
    Limits.pullback.lift
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk
          ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p))))
        ((Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
          (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl :
          Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
            Over.mk p))) hpbB ≫ Pm := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, hUlt]
      conv_rhs => rw [Category.assoc, hPmFst, ← Category.assoc, Limits.pullback.lift_fst]
    · rw [Category.assoc, Limits.pullback.lift_snd, hUlt2]
      conv_rhs => rw [Category.assoc, hPmSnd, ← Category.assoc, Limits.pullback.lift_snd, Category.comp_id]
  refine ⟨?_⟩
  apply (Over.forget (S[R])).map_injective
  simp only [Functor.map_comp]
  have hembmap : (Over.forget (S[R])).map (Over.homMk
      (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
      (by dsimp; rw [← Category.assoc, hπ]) :
      Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
        Over.mk (E.projectiveBundleπ ≫ p)) =
    Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
      ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := rfl
  rw [hactSub, hactE, hembmap]
  calc (Limits.pullback.lift
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk
          ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p))))
        ((Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
          (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl :
          Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
            Over.mk p))) hpbB ≫
      inducedProjectiveBundleActionGeneral p ((D.summand b).toSheafOfModules) Lsub) ≫
      Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)
      = Limits.pullback.lift
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk
            ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p))))
          ((Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
            (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl :
            Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
              Over.mk p))) hpbB ≫
        (inducedProjectiveBundleActionGeneral p ((D.summand b).toSheafOfModules) Lsub ≫
        Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
          ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)) :=
      Category.assoc _ _ _
    _ = Limits.pullback.lift
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk
            ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p))))
          ((Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
            (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl :
            Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
              Over.mk p))) hpbB ≫
        (Pm ≫ inducedProjectiveBundleActionGeneral p E L) := by
      rw [hStar]
    _ = (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk
          (Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
            ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b))
          (by dsimp; rw [← Category.assoc, hπ]) :
          Over.mk ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p) ⟶
            Over.mk (E.projectiveBundleπ ≫ p))) ≫
        (Limits.pullback.lift
          ((Over.forget (S[R])).map (snd (G[R]) (Over.mk (E.projectiveBundleπ ≫ p))))
          ((Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk E.projectiveBundleπ rfl :
            Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p))) hpbE ≫
        inducedProjectiveBundleActionGeneral p E L) := by
      rw [← Category.assoc _ Pm _, ← hlift, Category.assoc]

/-- For `X`, `E`, `L`, and a character-weight decomposition `D` as in `CharacterWeightDecomposition`,
each weight summand `E_b` is quasi-coherent and coherent, the split projection `E → E_b` induces a
closed immersion `Proj_X(Sym(E_b)) ↪ Proj_X(Sym(E))` over `X`, these closed immersions are
`G_m`-equivariant (`IsModHom`) for the induced projective-bundle actions, and they have pairwise
disjoint images for distinct characters. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2"]
theorem characterWeightSummand_projectiveBundle_closedImmersions
    {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules)
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) :
    letI : SheafOfModules.IsCoherent E := L.isCoherent
    letI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
    let a := (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p))
    let q := (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))
    let Eb : ℤ → X.Modules := fun b => (D.summand b).toSheafOfModules
    ∃ (hqc : ∀ b : ℤ, (Eb b).IsQuasicoherent),
      (∀ b : ℤ, (SheafOfModules.IsCoherent (Eb b))) ∧
      (letI : ∀ b : ℤ, (Eb b).IsQuasicoherent := hqc
       letI : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := fun b =>
         have : Epi (D.projection b) :=
           SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
         epi_comp _ _
       let emb : (b : ℤ) → (Eb b).projectiveBundle ⟶ E.projectiveBundle := fun b =>
         Scheme.Modules.projectiveBundleMap (𝟙 X) E (Eb b)
           ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)
       (∀ b : ℤ, IsClosedImmersion (emb b)) ∧
       (∃ (hπ : ∀ b : ℤ, emb b ≫ E.projectiveBundleπ = (Eb b).projectiveBundleπ)
          (actE : ModObj (G[R]) (Over.mk (E.projectiveBundleπ ≫ p)))
          (Lsub : ∀ b : ℤ,
            @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance (Eb b))
          (actSub : ∀ b : ℤ,
            ModObj (G[R]) (Over.mk ((Eb b).projectiveBundleπ ≫ p))),
          (let P : Over (S[R]) := Over.mk (E.projectiveBundleπ ≫ p)
           letI : ModObj (G[R]) P := actE
           let πP : P ⟶ Over.mk p := Over.homMk E.projectiveBundleπ rfl
           have hpbE : (Over.forget (S[R])).map (snd (G[R]) P) ≫ E.projectiveBundleπ =
               (Over.forget (S[R])).map ((G[R]) ◁ πP) ≫ q := by
             change (snd (G[R]) P ≫ πP).left = (((G[R]) ◁ πP) ≫ snd (G[R]) (Over.mk p)).left
             rw [whiskerLeft_snd]
           (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := P)) =
             Limits.pullback.lift
               ((Over.forget (S[R])).map (snd (G[R]) P))
               ((Over.forget (S[R])).map ((G[R]) ◁ πP))
               hpbE ≫ inducedProjectiveBundleAction p E L) ∧
          (∀ b : ℤ,
            (Scheme.Modules.pullback a).map (D.summand b).ι ≫ L.pullbackIso.hom =
              (Lsub b).pullbackIso.hom ≫ (Scheme.Modules.pullback q).map (D.summand b).ι) ∧
          (∀ b : ℤ,
            let Pb : Over (S[R]) := Over.mk ((Eb b).projectiveBundleπ ≫ p)
            letI : ModObj (G[R]) Pb := actSub b
            let πPb : Pb ⟶ Over.mk p := Over.homMk (Eb b).projectiveBundleπ rfl
            have hpbB : (Over.forget (S[R])).map (snd (G[R]) Pb) ≫ (Eb b).projectiveBundleπ =
                (Over.forget (S[R])).map ((G[R]) ◁ πPb) ≫ q := by
              change (snd (G[R]) Pb ≫ πPb).left =
                (((G[R]) ◁ πPb) ≫ snd (G[R]) (Over.mk p)).left
              rw [whiskerLeft_snd]
            (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Pb)) =
              Limits.pullback.lift
                ((Over.forget (S[R])).map (snd (G[R]) Pb))
                ((Over.forget (S[R])).map ((G[R]) ◁ πPb))
                hpbB ≫ inducedProjectiveBundleAction p (Eb b) (Lsub b)) ∧
          (∀ b : ℤ,
            letI : ModObj (G[R]) (Over.mk (E.projectiveBundleπ ≫ p)) := actE
            letI : ModObj (G[R]) (Over.mk ((Eb b).projectiveBundleπ ≫ p)) := actSub b
            IsModHom (G[R])
              (Over.homMk (emb b) (by dsimp; rw [← Category.assoc, hπ b]) :
                Over.mk ((Eb b).projectiveBundleπ ≫ p) ⟶
                  Over.mk (E.projectiveBundleπ ≫ p)))) ∧
       (∀ b c : ℤ, b ≠ c → Disjoint (Set.range (emb b)) (Set.range (emb c)))) := by
  obtain ⟨hqc, hcoh⟩ := characterWeightSummand_isQuasicoherent_and_isCoherent p E L haq D
  haveI : SheafOfModules.IsCoherent E := L.isCoherent
  haveI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  haveI : ∀ b : ℤ, ((D.summand b).toSheafOfModules).IsQuasicoherent := hqc
  haveI : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := fun b => by
    haveI : Epi (D.projection b) :=
      SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
    exact epi_comp _ _
  obtain ⟨Lsub, hInt, -⟩ := characterWeightSummand_linearizationExists p E L haq D
  obtain ⟨actE, hactE⟩ := projectiveBundle_modObj_exists p E L
  have hex := fun b => projectiveBundle_modObj_exists p ((D.summand b).toSheafOfModules) (Lsub b)
  let actSub : ∀ b : ℤ, ModObj (G[R]) (Over.mk
      (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules) ≫ p)) :=
    fun b => Classical.choose (hex b)
  have hactSub := fun b => Classical.choose_spec (hex b)
  have hπ : ∀ b : ℤ, Scheme.Modules.projectiveBundleMap (𝟙 X) E
        ((D.summand b).toSheafOfModules)
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) ≫
      E.projectiveBundleπ = (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) := by
    intro b
    haveI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
    haveI : ((D.summand b).toSheafOfModules).IsQuasicoherent := hqc b
    haveI : Epi ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := by
      have hsplit : Epi (D.projection b) :=
        SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
      exact epi_comp _ _
    simpa using Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ (𝟙 X) E
      ((D.summand b).toSheafOfModules)
      ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)
  refine ⟨hqc, hcoh, ?_, ?_, ?_⟩
  · intro b
    haveI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
    haveI : ((D.summand b).toSheafOfModules).IsQuasicoherent := hqc b
    haveI : Epi ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := by
      have hsplit : Epi (D.projection b) :=
        SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
      exact epi_comp _ _
    exact Scheme.Modules.projectiveBundleMap_id_isClosedImmersion_of_epi E
      ((D.summand b).toSheafOfModules)
      ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)
  · refine ⟨hπ, actE, Lsub, actSub, ?_, ?_, ?_, ?_⟩
    · exact hactE
    · exact hInt
    · intro b
      exact hactSub b
    · intro b
      haveI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
      haveI : ((D.summand b).toSheafOfModules).IsQuasicoherent := hqc b
      haveI : Epi ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) := by
        have hsplit : Epi (D.projection b) :=
          SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
        exact epi_comp _ _
      have hpbE : (Over.forget (S[R])).map
            (snd (G[R]) (Over.mk (E.projectiveBundleπ ≫ p))) ≫ E.projectiveBundleπ =
          (Over.forget (S[R])).map ((G[R]) ◁ (Over.homMk E.projectiveBundleπ rfl : Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p)) ≫
            (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) := by
        change (snd (G[R]) (Over.mk (E.projectiveBundleπ ≫ p)) ≫
            (Over.homMk E.projectiveBundleπ rfl : Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p)).left =
          (((G[R]) ◁ (Over.homMk E.projectiveBundleπ rfl : Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p)) ≫ snd (G[R]) (Over.mk p)).left
        rw [whiskerLeft_snd]
      have hpbB : (Over.forget (S[R])).map
            (snd (G[R]) (Over.mk
              ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p))) ≫
            (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) =
          (Over.forget (S[R])).map
            ((G[R]) ◁ (Over.homMk (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl : Over.mk (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules) ≫ p) ⟶ Over.mk p)) ≫
            (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) := by
        change (snd (G[R]) (Over.mk
              ((Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) ≫ p)) ≫
            (Over.homMk (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl : Over.mk (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules) ≫ p) ⟶ Over.mk p)).left =
          (((G[R]) ◁ (Over.homMk (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules)) rfl : Over.mk (Scheme.Modules.projectiveBundleπ ((D.summand b).toSheafOfModules) ≫ p) ⟶ Over.mk p)) ≫
            snd (G[R]) (Over.mk p)).left
        rw [whiskerLeft_snd]
      exact characterWeightSummand_emb_isModHom p E L haq D b (Lsub b) actE (actSub b) hpbE
        hactE hpbB (hactSub b) (hπ b) (hInt b)
  · intro b c hbc
    haveI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
    haveI : ((D.summand b).toSheafOfModules).IsQuasicoherent := hqc b
    haveI : ((D.summand c).toSheafOfModules).IsQuasicoherent := hqc c
    haveI : Epi (D.projection b) :=
      SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
    haveI : Epi (D.projection c) :=
      SplitEpi.epi ⟨(D.summand c).ι, D.inclusion_projection c⟩
    exact Scheme.isEmpty_pullback_iff.mp
      (Scheme.Modules.projectiveBundleMap_id_split_images_disjoint E
        ((D.summand b).toSheafOfModules) ((D.summand c).toSheafOfModules)
        (D.projection b) (D.projection c) (D.summand b).ι (D.summand c).ι
        (D.inclusion_projection b) (D.inclusion_projection c)
        (D.orthogonal b c hbc) (D.orthogonal c b (Ne.symm hbc)))

end HodgeAtoms
