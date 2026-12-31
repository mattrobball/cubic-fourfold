module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_assoc.beta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The defining property of the conjugate transformation, on hom-sets. -/
private theorem homEquiv_app_comp_conjugate {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    (d : C) {c : D} (k : L₁.obj d ⟶ c) :
    adj₂.homEquiv _ _ (α.app d ≫ k) =
      adj₁.homEquiv _ _ k ≫ (conjugateEquiv adj₁ adj₂ α).app c := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    (conjugateEquiv adj₁ adj₂ α).naturality k, ← Category.assoc (adj₁.unit.app d),
    unit_conjugateEquiv adj₁ adj₂ α d, Functor.map_comp, Category.assoc]

/-- Composition isomorphisms of left adjoints are associative as soon as their right-adjoint
mates are. -/
private theorem comp_assoc_of_mates
    {CV CW CZ CY : Type*} [Category* CV] [Category* CW] [Category* CZ] [Category* CY]
    {Lh : CV ⥤ CW} {Rh : CW ⥤ CV} {Lg : CW ⥤ CZ} {Rg : CZ ⥤ CW} {Lf : CZ ⥤ CY} {Rf : CY ⥤ CZ}
    (adjh : Lh ⊣ Rh) (adjg : Lg ⊣ Rg) (adjf : Lf ⊣ Rf)
    {Lgh : CV ⥤ CZ} {Rgh : CZ ⥤ CV} (adjgh : Lgh ⊣ Rgh)
    {Lfg : CW ⥤ CY} {Rfg : CY ⥤ CW} (adjfg : Lfg ⊣ Rfg)
    {L₁ L₂ : CV ⥤ CY} {R₁ R₂ : CY ⥤ CV} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (θgh : Lh ⋙ Lg ⟶ Lgh) (θfg : Lg ⋙ Lf ⟶ Lfg) (θ₁ : Lgh ⋙ Lf ⟶ L₁)
    (θ₂ : Lh ⋙ Lfg ⟶ L₂) (c : L₂ ⟶ L₁)
    (hm : ∀ N : CY,
      (conjugateEquiv adj₁ (adjgh.comp adjf) θ₁).app N ≫
          (conjugateEquiv adjgh (adjh.comp adjg) θgh).app (Rf.obj N) =
        (conjugateEquiv adj₁ adj₂ c).app N ≫
          (conjugateEquiv adj₂ (adjh.comp adjfg) θ₂).app N ≫
          Rh.map ((conjugateEquiv adjfg (adjg.comp adjf) θfg).app N))
    (M : CV) :
    Lf.map (θgh.app M) ≫ θ₁.app M = θfg.app (Lh.obj M) ≫ θ₂.app M ≫ c.app M := by
  apply (adjf.homEquiv _ _).injective
  apply (adjg.homEquiv _ _).injective
  apply (adjh.homEquiv _ _).injective
  have h₁ : (adjgh.comp adjf).homEquiv M (L₁.obj M) (θ₁.app M) =
      adj₁.unit.app M ≫ (conjugateEquiv adj₁ (adjgh.comp adjf) θ₁).app (L₁.obj M) := by
    have h := homEquiv_app_comp_conjugate adj₁ (adjgh.comp adjf) θ₁ M (𝟙 (L₁.obj M))
    rw [Category.comp_id, Adjunction.homEquiv_id] at h
    exact h
  have hc : adj₂.homEquiv M (L₁.obj M) (c.app M) =
      adj₁.unit.app M ≫ (conjugateEquiv adj₁ adj₂ c).app (L₁.obj M) := by
    have h := homEquiv_app_comp_conjugate adj₁ adj₂ c M (𝟙 (L₁.obj M))
    rw [Category.comp_id, Adjunction.homEquiv_id] at h
    exact h
  have hL : adjh.homEquiv _ _ (adjg.homEquiv _ _ (adjf.homEquiv _ _
        (Lf.map (θgh.app M) ≫ θ₁.app M))) =
      (adj₁.unit.app M ≫ (conjugateEquiv adj₁ (adjgh.comp adjf) θ₁).app (L₁.obj M)) ≫
        (conjugateEquiv adjgh (adjh.comp adjg) θgh).app (Rf.obj (L₁.obj M)) := by
    rw [adjf.homEquiv_naturality_left, ← h₁, Adjunction.comp_homEquiv]
    have h := homEquiv_app_comp_conjugate adjgh (adjh.comp adjg) θgh M
      (c := Rf.obj (L₁.obj M)) ((adjgh.homEquiv _ _).symm
        (adjgh.homEquiv _ _ (adjf.homEquiv _ _ (θ₁.app M))))
    rw [Equiv.symm_apply_apply, Adjunction.comp_homEquiv] at h
    exact h
  have hR : adjh.homEquiv _ _ (adjg.homEquiv _ _ (adjf.homEquiv _ _
        (θfg.app (Lh.obj M) ≫ θ₂.app M ≫ c.app M))) =
      (adj₁.unit.app M ≫ (conjugateEquiv adj₁ adj₂ c).app (L₁.obj M)) ≫
        (conjugateEquiv adj₂ (adjh.comp adjfg) θ₂).app (L₁.obj M) ≫
        Rh.map ((conjugateEquiv adjfg (adjg.comp adjf) θfg).app (L₁.obj M)) := by
    have h := homEquiv_app_comp_conjugate adjfg (adjg.comp adjf) θfg (Lh.obj M)
      (c := L₁.obj M) (θ₂.app M ≫ c.app M)
    rw [Adjunction.comp_homEquiv] at h
    refine (congrArg (adjh.homEquiv _ _) h).trans ?_
    rw [adjh.homEquiv_naturality_right]
    have h' := homEquiv_app_comp_conjugate adj₂ (adjh.comp adjfg) θ₂ M
      (c := L₁.obj M) (c.app M)
    rw [Adjunction.comp_homEquiv] at h'
    refine (congrArg (· ≫ _) h').trans ?_
    rw [hc]
    exact Category.assoc _ _ _
  refine hL.trans (Eq.trans ?_ hR.symm)
  simp only [Category.assoc, hm]

/-- Composition isomorphisms of left adjoints are associative as soon as a faithful functor
identifies the images of their right-adjoint mates with morphisms satisfying the corresponding
identity. All adjunctions are read off from the four identifications. -/
private theorem comp_assoc_of_mate_images
    {CV CW CZ CY E : Type*} [Category* CV] [Category* CW] [Category* CZ] [Category* CY]
    [Category* E]
    {Lh : CV ⥤ CW} {Rh : CW ⥤ CV} {Lg : CW ⥤ CZ} {Rg : CZ ⥤ CW} {Lf : CZ ⥤ CY} {Rf : CY ⥤ CZ}
    {adjh : Lh ⊣ Rh} {adjg : Lg ⊣ Rg} {adjf : Lf ⊣ Rf}
    {Lgh : CV ⥤ CZ} {Rgh : CZ ⥤ CV} {adjgh : Lgh ⊣ Rgh}
    {Lfg : CW ⥤ CY} {Rfg : CY ⥤ CW} {adjfg : Lfg ⊣ Rfg}
    {L₁ L₂ : CV ⥤ CY} {R₁ R₂ : CY ⥤ CV} {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂}
    {θgh : Lh ⋙ Lg ≅ Lgh} {θfg : Lg ⋙ Lf ≅ Lfg} {θ₁ : Lgh ⋙ Lf ≅ L₁}
    {θ₂ : Lh ⋙ Lfg ≅ L₂} {U : CV ⥤ E}
    {b₁ : ∀ N : CY, U.obj (R₁.obj N) ⟶ U.obj (Rgh.obj (Rf.obj N))}
    {b₂ : ∀ N : CZ, U.obj (Rgh.obj N) ⟶ U.obj (Rh.obj (Rg.obj N))}
    {bc : ∀ N : CY, U.obj (R₁.obj N) ⟶ U.obj (R₂.obj N)}
    {b₃ : ∀ N : CY, U.obj (R₂.obj N) ⟶ U.obj (Rh.obj (Rfg.obj N))}
    {b₄ : ∀ N : CY, U.obj (Rh.obj (Rfg.obj N)) ⟶ U.obj (Rh.obj (Rg.obj (Rf.obj N)))}
    (h₁ : ∀ N, U.map ((conjugateIsoEquiv adj₁ (adjgh.comp adjf) θ₁).hom.app N) = b₁ N)
    (h₂ : ∀ N, U.map ((conjugateIsoEquiv adjgh (adjh.comp adjg) θgh).hom.app N) = b₂ N)
    (h₃ : ∀ N, U.map ((conjugateIsoEquiv adj₂ (adjh.comp adjfg) θ₂).hom.app N) = b₃ N)
    (h₄ : ∀ N, U.map (Rh.map ((conjugateIsoEquiv adjfg (adjg.comp adjf) θfg).hom.app N)) = b₄ N)
    (c : L₂ ≅ L₁) (hU : U.Faithful)
    (hc : ∀ N, U.map ((conjugateIsoEquiv adj₁ adj₂ c).hom.app N) = bc N)
    (hb : ∀ N, b₁ N ≫ b₂ (Rf.obj N) = bc N ≫ b₃ N ≫ b₄ N) (M : CV) :
    Lf.map (θgh.hom.app M) ≫ θ₁.hom.app M =
      θfg.hom.app (Lh.obj M) ≫ θ₂.hom.app M ≫ c.hom.app M := by
  refine comp_assoc_of_mates adjh adjg adjf adjgh adjfg adj₁ adj₂ θgh.hom θfg.hom θ₁.hom
    θ₂.hom c.hom (fun N => ?_) M
  apply hU.map_injective
  simp only [Functor.map_comp]
  exact ((congrArg₂ (· ≫ ·) (h₁ N) (h₂ (Rf.obj N))).trans (hb N)).trans
    (congrArg₂ (· ≫ ·) (hc N) (congrArg₂ (· ≫ ·) (h₃ N) (h₄ N))).symm

/-- On underlying sheaves, the module direct image of a map is the direct image of its
underlying map. -/
private theorem toSheaf_map_moduleDirectImage_map
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u + 1}} {T : Sheaf K CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism R T) {M N : SheafOfModules.{u + 1} (ringCatSheaf T)} {x : M ⟶ N}
    {y : (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M ⟶
      (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N}
    (h : (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).map x = y) :
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).map ((Sheaf.moduleDirectImage φ).map x) =
      φ.geometric.R.map y := by
  subst h
  apply Sheaf.hom_ext
  ext U t
  exact Sheaf.moduleDirectImage_map_app φ _ U t

local notation "O(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- Cancel a transport against its inverse. -/
private theorem eq_eqToHom_eqToHom_comp {C : Type*} [Category* C] {a b d : C} (p : a = b)
    (q : b = a) (x : a ⟶ d) : x = eqToHom p ≫ eqToHom q ≫ x := by
  subst p
  simp

/-- The mate of an identity isomorphism is the identity. -/
private theorem map_conjugate_refl {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (t : L ≅ L) (ht : t = Iso.refl L) (U : C ⥤ E) (N : D) :
    U.map ((conjugateIsoEquiv a a t).hom.app N) = 𝟙 (U.obj (R.obj N)) := by
  subst ht
  rw [conjugateIsoEquiv_apply_hom]
  exact (congrArg U.map (NatTrans.congr_app (conjugateEquiv_id a) N)).trans (U.map_id _)

unseal dmModulePullback in
/-- The defining mate equation of a canonical composition isomorphism, with the adjunctions
written for the unfolded module pullbacks. -/
private theorem toSheaf_conjugate_of_compSpec {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (θ : dmModulePullback g hW hZ ⋙ dmModulePullback f hZ hY ≅ dmModulePullback (f.vcomp g) hW hY)
    (h : DmModulePullbackCompSpec f g hY hZ hW θ)
    (M : SheafOfModules.{u + 1} (ringCatSheaf O(Y))) :
    (SheafOfModules.toSheaf (ringCatSheaf O(W)) ⋙
        sheafCompose (etaleTopology W.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
        ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction O(W) O(Y)
          (inducedEtaleRingedToposMorphism (f.vcomp g) hW hY))
          ((Sheaf.modulePullbackDirectImageAdjunction O(W) O(Z)
          (inducedEtaleRingedToposMorphism g hW hZ)).comp (Sheaf.modulePullbackDirectImageAdjunction O(Z) O(Y)
          (inducedEtaleRingedToposMorphism f hZ hY)))
          θ).hom.app M) =
      (etaleRingedToposCompositionIso g f hW hZ hY).toGeometricIso.beta.hom.app
        ((SheafOfModules.toSheaf (ringCatSheaf O(Y)) ⋙
          sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M) := by
  unfold DmModulePullbackCompSpec at h
  have h2 := h.2 M
  revert h2
  try rw [proof_irrel (@HodgeAtoms.dmModulePullback._proof_1 W)]
  try rw [proof_irrel (@HodgeAtoms.dmModulePullback._proof_1 Y)]
  try rw [proof_irrel (@HodgeAtoms.dmModulePullback._proof_1 Z)]
  try rw [proof_irrel (@HodgeAtoms.dmModulePullback._proof_2 Z)]
  try rw [proof_irrel (@HodgeAtoms.dmModulePullback._proof_3 Z)]
  try rw [proof_irrel (@HodgeAtoms.dmModulePullback._proof_2 Y)]
  try rw [proof_irrel (@HodgeAtoms.dmModulePullback._proof_3 Y)]
  exact id

/-- Replacing the left adjoint along the identity equality does not change an adjunction. -/
private theorem ofNatIsoLeft_eqToIso_self {A B : Type*} [Category* A] [Category* B]
    {L : A ⥤ B} {R : B ⥤ A} (a : L ⊣ R) (e : L = L) : a.ofNatIsoLeft (eqToIso e) = a := by
  ext X
  simp

/-- Mates of isomorphisms that agree up to equality of the functors agree. -/
private theorem conjugate_app_transfer {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {L₁ L₁' : A ⥤ B} {L₂ L₂' : B ⥤ C} {L₃ L₃' : A ⥤ C} {R₁ : B ⥤ A} {R₂ : C ⥤ B} {R₃ : C ⥤ A}
    (h₁ : L₁' = L₁) (h₂ : L₂' = L₂) (h₃ : L₃' = L₃) (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a₃ : L₃ ⊣ R₃)
    (a₁' : L₁' ⊣ R₁) (a₂' : L₂' ⊣ R₂) (a₃' : L₃' ⊣ R₃)
    (ha₁ : a₁' = a₁.ofNatIsoLeft (eqToIso h₁.symm)) (ha₂ : a₂' = a₂.ofNatIsoLeft (eqToIso h₂.symm))
    (ha₃ : a₃' = a₃.ofNatIsoLeft (eqToIso h₃.symm))
    (θ : L₁ ⋙ L₂ ≅ L₃) (θ' : L₁' ⋙ L₂' ≅ L₃') (hθ : HEq θ θ') (N : C) :
    (conjugateIsoEquiv a₃' (a₁'.comp a₂') θ').hom.app N =
      (conjugateIsoEquiv a₃ (a₁.comp a₂) θ).hom.app N := by
  subst h₁ h₂ h₃
  obtain rfl := eq_of_heq hθ
  rw [ha₁, ha₂, ha₃, ofNatIsoLeft_eqToIso_self a₁, ofNatIsoLeft_eqToIso_self a₂,
    ofNatIsoLeft_eqToIso_self a₃]

/-- The adjunction between module pullback and module direct image along a morphism of
Deligne–Mumford stacks. -/
private noncomputable def pullbackAdj {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) :
    dmModulePullback g hZ hY ⊣
      Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hZ hY) :=
  (Sheaf.modulePullbackDirectImageAdjunction O(Z) O(Y)
    (inducedEtaleRingedToposMorphism g hZ hY)).ofNatIsoLeft
      (eqToIso (dmModulePullback_def g hZ hY).symm)

private theorem pullbackAdj_eq {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) :
    pullbackAdj g hZ hY = (Sheaf.modulePullbackDirectImageAdjunction O(Z) O(Y)
      (inducedEtaleRingedToposMorphism g hZ hY)).ofNatIsoLeft
        (eqToIso (dmModulePullback_def g hZ hY).symm) := by
  delta pullbackAdj
  with_reducible rfl

unseal dmModulePullback in
/-- The canonical composition isomorphism, with the module pullbacks unfolded. -/
private noncomputable def unfoldedComp {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) :
    Sheaf.modulePullback O(W) O(Z) (inducedEtaleRingedToposMorphism g hW hZ) ⋙
        Sheaf.modulePullback O(Z) O(Y) (inducedEtaleRingedToposMorphism f hZ hY) ≅
      Sheaf.modulePullback O(W) O(Y) (inducedEtaleRingedToposMorphism (f.vcomp g) hW hY) :=
  dmModulePullbackComp f g hY hZ hW

unseal dmModulePullback in
private theorem unfoldedComp_heq {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) :
    HEq (unfoldedComp f g hY hZ hW) (dmModulePullbackComp f g hY hZ hW) := by
  delta unfoldedComp
  exact HEq.rfl

unseal dmModulePullback in
/-- The mate equation of the canonical composition isomorphism with the module pullbacks
unfolded. -/
private theorem toSheaf_unfoldedComp_mate {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (M : SheafOfModules.{u + 1} (ringCatSheaf O(Y))) :
    (SheafOfModules.toSheaf (ringCatSheaf O(W)) ⋙
        sheafCompose (etaleTopology W.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
        ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction O(W) O(Y)
          (inducedEtaleRingedToposMorphism (f.vcomp g) hW hY))
          ((Sheaf.modulePullbackDirectImageAdjunction O(W) O(Z)
          (inducedEtaleRingedToposMorphism g hW hZ)).comp
            (Sheaf.modulePullbackDirectImageAdjunction O(Z) O(Y)
          (inducedEtaleRingedToposMorphism f hZ hY)))
          (unfoldedComp f g hY hZ hW)).hom.app M) =
      (etaleRingedToposCompositionIso g f hW hZ hY).toGeometricIso.beta.hom.app
        ((SheafOfModules.toSheaf (ringCatSheaf O(Y)) ⋙
          sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M) :=
  toSheaf_conjugate_of_compSpec f g hY hZ hW (dmModulePullbackComp f g hY hZ hW)
    (dmModulePullbackComp_exists f g hY hZ hW).choose_spec M

/-- Unfolding the module pullbacks does not change the mate of the composition isomorphism. -/
private theorem comp_mate_eq_unfolded {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (M : SheafOfModules.{u + 1} (ringCatSheaf O(Y))) :
    (conjugateIsoEquiv (pullbackAdj (f.vcomp g) hW hY)
      ((pullbackAdj g hW hZ).comp (pullbackAdj f hZ hY))
      (dmModulePullbackComp f g hY hZ hW)).hom.app M =
    (conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction O(W) O(Y)
        (inducedEtaleRingedToposMorphism (f.vcomp g) hW hY))
      ((Sheaf.modulePullbackDirectImageAdjunction O(W) O(Z)
        (inducedEtaleRingedToposMorphism g hW hZ)).comp
        (Sheaf.modulePullbackDirectImageAdjunction O(Z) O(Y)
          (inducedEtaleRingedToposMorphism f hZ hY)))
      (unfoldedComp f g hY hZ hW)).hom.app M :=
  conjugate_app_transfer (dmModulePullback_def g hW hZ) (dmModulePullback_def f hZ hY)
    (dmModulePullback_def (f.vcomp g) hW hY)
    (Sheaf.modulePullbackDirectImageAdjunction O(W) O(Z)
      (inducedEtaleRingedToposMorphism g hW hZ))
    (Sheaf.modulePullbackDirectImageAdjunction O(Z) O(Y)
      (inducedEtaleRingedToposMorphism f hZ hY))
    (Sheaf.modulePullbackDirectImageAdjunction O(W) O(Y)
      (inducedEtaleRingedToposMorphism (f.vcomp g) hW hY))
    (pullbackAdj g hW hZ) (pullbackAdj f hZ hY) (pullbackAdj (f.vcomp g) hW hY)
    (pullbackAdj_eq g hW hZ) (pullbackAdj_eq f hZ hY) (pullbackAdj_eq (f.vcomp g) hW hY)
    (unfoldedComp f g hY hZ hW) (dmModulePullbackComp f g hY hZ hW)
    (unfoldedComp_heq f g hY hZ hW) M

/-- The mate of the canonical composition isomorphism of module pullbacks is, on underlying
sheaves, the composition comparison of the étale ringed topoi. -/
private theorem toSheaf_comp_mate {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (M : SheafOfModules.{u + 1} (ringCatSheaf O(Y))) :
    (SheafOfModules.toSheaf (ringCatSheaf O(W)) ⋙
        sheafCompose (etaleTopology W.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
        ((conjugateIsoEquiv (pullbackAdj (f.vcomp g) hW hY)
          ((pullbackAdj g hW hZ).comp (pullbackAdj f hZ hY))
          (dmModulePullbackComp f g hY hZ hW)).hom.app M) =
      (etaleRingedToposCompositionIso g f hW hZ hY).toGeometricIso.beta.hom.app
        ((SheafOfModules.toSheaf (ringCatSheaf O(Y)) ⋙
          sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M) :=
  (congrArg (fun z => (SheafOfModules.toSheaf (ringCatSheaf O(W)) ⋙
      sheafCompose (etaleTopology W.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map z)
    (comp_mate_eq_unfolded f g hY hZ hW M)).trans
    (toSheaf_unfoldedComp_mate f g hY hZ hW M)

unseal dmModulePullback in
/-- The pullback–direct-image adjunction of a morphism of Deligne–Mumford stacks is the
ringed-topos module adjunction written for the module pullback. -/
private theorem dmModulePullbackAdj_eq_pullbackAdj {Y Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y Z) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) :
    dmModulePullbackAdj g hZ hY = pullbackAdj g hZ hY := by
  have h : HEq (dmModulePullbackAdj g hZ hY)
      (Sheaf.modulePullbackDirectImageAdjunction O(Z) O(Y)
        (inducedEtaleRingedToposMorphism g hZ hY)) := by
    have h1 : dmModulePullbackAdj g hZ hY =
        @id (dmModulePullback g hZ hY ⊣
            Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hZ hY))
          (Sheaf.modulePullbackDirectImageAdjunction O(Z) O(Y)
            (inducedEtaleRingedToposMorphism g hZ hY)) := by
      delta dmModulePullbackAdj
      exact Eq.refl _
    exact (heq_of_eq h1).trans HEq.rfl
  have key : ∀ {L L' : SheafOfModules.{u + 1} (ringCatSheaf O(Z)) ⥤
        SheafOfModules.{u + 1} (ringCatSheaf O(Y))}
      {R : SheafOfModules.{u + 1} (ringCatSheaf O(Y)) ⥤
        SheafOfModules.{u + 1} (ringCatSheaf O(Z))}
      (e : L' = L) (a : L ⊣ R) (a' : L' ⊣ R), HEq a' a → a' = a.ofNatIsoLeft (eqToIso e.symm) := by
    intro L L' R e a a' ha
    subst e
    obtain rfl := eq_of_heq ha
    exact (ofNatIsoLeft_eqToIso_self a' _).symm
  exact (key (dmModulePullback_def g hZ hY) _ _ h).trans (pullbackAdj_eq g hZ hY).symm

/-- The mate, under the pullback–direct-image adjunctions, of the composition isomorphism of
module pullbacks is on underlying sheaves the composition comparison of the étale ringed topoi. -/
theorem toSheaf_dmModulePullbackComp_conjugate {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) :
    (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology W.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
        ((conjugateIsoEquiv (dmModulePullbackAdj (f.vcomp g) hW hY)
          ((dmModulePullbackAdj g hW hZ).comp (dmModulePullbackAdj f hZ hY))
          (dmModulePullbackComp f g hY hZ hW)).hom.app M) =
      (etaleRingedToposCompositionIso g f hW hZ hY).toGeometricIso.beta.hom.app
        ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M) := by
  rw [dmModulePullbackAdj_eq_pullbackAdj, dmModulePullbackAdj_eq_pullbackAdj,
    dmModulePullbackAdj_eq_pullbackAdj]
  exact toSheaf_comp_mate f g hY hZ hW M

/-- The mate of a canonical composition isomorphism, after a further direct image. -/
private theorem toSheaf_map_comp_mate {Y Z W V : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W) (h : StackInGroupoids.Hom W V)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (hV : IsDeligneMumford V) (M : SheafOfModules.{u + 1} (ringCatSheaf O(Y))) :
    (SheafOfModules.toSheaf (ringCatSheaf O(V)) ⋙
        sheafCompose (etaleTopology V.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
        ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism h hV hW)).map
          ((conjugateIsoEquiv (pullbackAdj (f.vcomp g) hW hY)
            ((pullbackAdj g hW hZ).comp (pullbackAdj f hZ hY))
            (dmModulePullbackComp f g hY hZ hW)).hom.app M)) =
      (inducedEtaleRingedToposMorphism h hV hW).geometric.R.map
        ((etaleRingedToposCompositionIso g f hW hZ hY).toGeometricIso.beta.hom.app
          ((SheafOfModules.toSheaf (ringCatSheaf O(Y)) ⋙
            sheafCompose (etaleTopology Y.toSchPseudofunctor)
              (forget AddCommGrpCat.{u + 1})).obj M)) :=
  toSheaf_map_moduleDirectImage_map (inducedEtaleRingedToposMorphism h hV hW)
    (toSheaf_comp_mate f g hY hZ hW M)

/-- The mate of the comparison between pullbacks along equal morphisms, on underlying sheaves. -/
private theorem toSheaf_congr_mate {Y V : StackInGroupoids.{u}} {k k' : StackInGroupoids.Hom Y V}
    (hV : IsDeligneMumford V) (hY : IsDeligneMumford Y) (e : k' = k)
    (N : SheafOfModules.{u + 1} (ringCatSheaf O(Y))) :
    (SheafOfModules.toSheaf (ringCatSheaf O(V)) ⋙
        sheafCompose (etaleTopology V.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
        ((conjugateIsoEquiv (pullbackAdj k hV hY) (pullbackAdj k' hV hY)
          (dmModulePullbackCongr hV hY e)).hom.app N) =
      eqToHom (congrArg (fun m => (SheafOfModules.toSheaf (ringCatSheaf O(V)) ⋙
        sheafCompose (etaleTopology V.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism m hV hY)).obj N)) e.symm) := by
  subst e
  exact map_conjugate_refl (pullbackAdj k' hV hY) _
    ((dmModulePullbackCongr_def hV hY rfl).trans (eqToIso_refl _)) _ N

/-- The associativity of the composition comparisons, for the sheaf underlying a module, solved
for the comparison along the other bracketing. -/
private theorem beta_assoc_solved {Y Z W V : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (h : StackInGroupoids.Hom W V)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (hV : IsDeligneMumford V) (e : (f.vcomp g).vcomp h = f.vcomp (g.vcomp h))
    (F : Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))) :
    (etaleRingedToposCompositionIso (g.vcomp h) f hV hZ hY).toGeometricIso.beta.hom.app F ≫
        (etaleRingedToposCompositionIso h g hV hW hZ).toGeometricIso.beta.hom.app
          ((inducedEtaleRingedToposMorphism f hZ hY).geometric.R.obj F) =
      eqToHom (congrArg (fun k => (inducedEtaleRingedToposMorphism k hV hY).geometric.R.obj F)
          e.symm) ≫
        (etaleRingedToposCompositionIso h (f.vcomp g) hV hW hY).toGeometricIso.beta.hom.app F ≫
        (inducedEtaleRingedToposMorphism h hV hW).geometric.R.map
          ((etaleRingedToposCompositionIso g f hW hZ hY).toGeometricIso.beta.hom.app F) :=
  (eq_eqToHom_eqToHom_comp _ (congrArg
    (fun k => (inducedEtaleRingedToposMorphism k hV hY).geometric.R.obj F) e) _).trans
    (congrArg (_ ≫ ·) (etaleRingedToposCompositionIso_beta_assoc h g f e hV hW hZ hY F).symm)

/-- Composition of the canonical composition isomorphisms of module pullbacks is associative. -/
theorem dmModulePullbackComp_assoc {Y Z W V : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (h : StackInGroupoids.Hom W V)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (hV : IsDeligneMumford V) (e : (f.vcomp g).vcomp h = f.vcomp (g.vcomp h))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing V.toSchPseudofunctor))) :
    (dmModulePullback f hZ hY).map ((dmModulePullbackComp g h hZ hW hV).hom.app M) ≫
        (dmModulePullbackComp f (g.vcomp h) hY hZ hV).hom.app M =
      (dmModulePullbackComp f g hY hZ hW).hom.app ((dmModulePullback h hV hW).obj M) ≫
        (dmModulePullbackComp (f.vcomp g) h hY hW hV).hom.app M ≫
        (dmModulePullbackCongr hV hY e).hom.app M :=
  comp_assoc_of_mate_images
    (U := SheafOfModules.toSheaf (ringCatSheaf O(V)) ⋙
      sheafCompose (etaleTopology V.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1}))
    (toSheaf_comp_mate f (g.vcomp h) hY hZ hV)
    (fun N => toSheaf_comp_mate g h hZ hW hV N)
    (toSheaf_comp_mate (f.vcomp g) h hY hW hV)
    (toSheaf_map_comp_mate f g h hY hZ hW hV)
    (dmModulePullbackCongr hV hY e) inferInstance
    (toSheaf_congr_mate hV hY e)
    (fun N => beta_assoc_solved f g h hY hZ hW hV e _) M

end HodgeAtoms
