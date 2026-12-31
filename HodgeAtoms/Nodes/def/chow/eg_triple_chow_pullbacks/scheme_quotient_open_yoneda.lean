module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_properties
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_torsor_identification
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorPullbackFst_isModHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma discreteCat_hom_ext' {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (f g : a ⟶ b) : f = g := by
  cases f; cases g; rfl

private def discreteCat_hom_of_eq' {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (h : a.down.as = b.down.as) : a ⟶ b :=
  Discrete.eqToHom h

private lemma discreteCat_eq_of_hom' {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (f : a ⟶ b) : a.down.as = b.down.as :=
  Discrete.eq_of_hom f

private def discreteCat_iso_of_eq' {α : Type u} {a b : discreteCat.{u, u + 1}.obj α}
    (h : a.down.as = b.down.as) : a ≅ b :=
  { hom := discreteCat_hom_of_eq' h
    inv := discreteCat_hom_of_eq' h.symm
    hom_inv_id := discreteCat_hom_ext' _ _
    inv_hom_id := discreteCat_hom_ext' _ _ }

private lemma functor_map_comp_apply {C : Type*} [Category C] (F : C ⥤ Type u)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a) :
    F.map g (F.map f x) = F.map (f ≫ g) x :=
  (ConcreteCategory.congr_hom (F.map_comp f g) x).symm

section TwoYoneda

/-- Abstract 2-Yoneda uniqueness for strong transformations out of a discrete representable
pseudofunctor `P`: two strong transformations `f, g : P ⟶ Z` are 2-isomorphic as soon as
their values on `idB : P(B)` are isomorphic in `Z(B)`. -/
def strongTrans_iso_of_discrete {B : Scheme.{u}} {P Z : SchPseudofunctor.{u}}
    (idB : P.obj ⟨op B⟩)
    (ptObj : ∀ (U : Scheme.{u}ᵒᵖ), P.obj ⟨U⟩ → (U.unop ⟶ B))
    (hmap : ∀ (U : Scheme.{u}ᵒᵖ) (a : P.obj ⟨U⟩),
      (P.map (ptObj U a).op.toLoc).toFunctor.obj idB = a)
    (hcomp : ∀ {U V : Scheme.{u}ᵒᵖ} (u : (⟨U⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ ⟨V⟩)
      (a : P.obj ⟨U⟩),
      (ptObj U a).op.toLoc ≫ u = (ptObj V ((P.map u).toFunctor.obj a)).op.toLoc)
    (heq : ∀ (U : Scheme.{u}ᵒᵖ) {a b : P.obj ⟨U⟩}, (a ⟶ b) → a = b)
    (hsub : ∀ (U : Scheme.{u}ᵒᵖ) (a b : P.obj ⟨U⟩), Subsingleton (a ⟶ b))
    (f g : P ⟶ Z)
    (α : (f.app ⟨op B⟩).toFunctor.obj idB ≅ (g.app ⟨op B⟩).toFunctor.obj idB) :
    f ≅ g := by
  let compIso : ∀ (U : Scheme.{u}ᵒᵖ) (a : P.obj ⟨U⟩),
      (f.app ⟨U⟩).toFunctor.obj a ≅ (g.app ⟨U⟩).toFunctor.obj a := fun U a =>
    let p : (⟨op B⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ ⟨U⟩ := (ptObj U a).op.toLoc
    (f.app ⟨U⟩).toFunctor.mapIso (eqToIso (hmap U a).symm) ≪≫
      (Cat.Hom.toNatIso (f.naturality p)).app idB ≪≫
      (Z.map p).toFunctor.mapIso α ≪≫
      ((Cat.Hom.toNatIso (g.naturality p)).app idB).symm ≪≫
      (g.app ⟨U⟩).toFunctor.mapIso (eqToIso (hmap U a))
  refine Pseudofunctor.StrongTrans.isoMk
    (fun U => Cat.Hom.isoMk (NatIso.ofComponents (fun a => compIso U.as a) (fun {a b} φ => by
      have hab : a = b := heq U.as φ
      subst hab
      have hφ : φ = 𝟙 a := (hsub U.as a a).elim φ (𝟙 a)
      subst hφ
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])))
    (fun {U V} u => by
      apply Cat.Hom₂.ext
      ext a
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
      change (compIso V.as ((P.map u).toFunctor.obj a)).hom ≫ (g.naturality u).hom.toNatTrans.app a =
        (f.naturality u).hom.toNatTrans.app a ≫ (Z.map u).toFunctor.map (compIso U.as a).hom
      symm
      let p : (⟨op B⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ U := (ptObj U.as a).op.toLoc
      generalize hq_def : (ptObj V.as ((P.map u).toFunctor.obj a)).op.toLoc = q
      have hpq : p ≫ u = q := hq_def ▸ hcomp u a
      have hPa : (P.map p).toFunctor.obj idB = a := hmap U.as a
      have hQa : (P.map q).toFunctor.obj idB = (P.map u).toFunctor.obj a :=
        hq_def ▸ hmap V.as ((P.map u).toFunctor.obj a)
      have hfnat_a : (f.app V).toFunctor.map ((P.map u).toFunctor.map (eqToHom hPa.symm)) ≫
          (f.naturality u).hom.toNatTrans.app ((P.map p).toFunctor.obj idB) =
          (f.naturality u).hom.toNatTrans.app a ≫
            (Z.map u).toFunctor.map ((f.app U).toFunctor.map (eqToHom hPa.symm)) :=
        (Cat.Hom.toNatIso (f.naturality u)).hom.naturality (eqToHom hPa.symm)
      have hgnat_a : (g.app V).toFunctor.map ((P.map u).toFunctor.map (eqToHom hPa)) ≫
          (g.naturality u).hom.toNatTrans.app a =
          (g.naturality u).hom.toNatTrans.app ((P.map p).toFunctor.obj idB) ≫
            (Z.map u).toFunctor.map ((g.app U).toFunctor.map (eqToHom hPa)) :=
        (Cat.Hom.toNatIso (g.naturality u)).hom.naturality (eqToHom hPa)
      have hfcomp := cat_strongTrans_nat_comp_app f p u idB
      have hgcomp := cat_strongTrans_nat_comp_app g p u idB
      have hZcomp_α : (Z.mapComp p u).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) ≫
          (Z.map u).toFunctor.map ((Z.map p).toFunctor.map α.hom) =
          (Z.map (p ≫ u)).toFunctor.map α.hom ≫
            (Z.mapComp p u).hom.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) :=
        ((Cat.Hom.toNatIso (Z.mapComp p u)).hom.naturality α.hom).symm
      dsimp only [compIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
        eqToIso.hom]
      have hcompV : ((f.app V).toFunctor.map (eqToHom (hmap V.as ((P.map u).toFunctor.obj a)).symm) ≫
          ((Cat.Hom.toNatIso (f.naturality (ptObj V.as ((P.map u).toFunctor.obj a)).op.toLoc)).app idB).hom ≫
          (Z.map (ptObj V.as ((P.map u).toFunctor.obj a)).op.toLoc).toFunctor.map α.hom ≫
          ((Cat.Hom.toNatIso (g.naturality (ptObj V.as ((P.map u).toFunctor.obj a)).op.toLoc)).app idB).inv ≫
          (g.app V).toFunctor.map (eqToHom (hmap V.as ((P.map u).toFunctor.obj a)))) =
          ((f.app V).toFunctor.map (eqToHom hQa.symm) ≫
          (f.naturality q).hom.toNatTrans.app idB ≫
          (Z.map q).toFunctor.map α.hom ≫
          (g.naturality q).inv.toNatTrans.app idB ≫
          (g.app V).toFunctor.map (eqToHom hQa)) := by
        cases hq_def; rfl
      rw [hcompV]
      clear hcompV hq_def
      subst hpq
      change (f.naturality u).hom.toNatTrans.app a ≫
          (Z.map u).toFunctor.map ((f.app U).toFunctor.map (eqToHom hPa.symm) ≫
            (f.naturality p).hom.toNatTrans.app idB ≫ (Z.map p).toFunctor.map α.hom ≫
            (g.naturality p).inv.toNatTrans.app idB ≫ (g.app U).toFunctor.map (eqToHom hPa)) =
          ((f.app V).toFunctor.map (eqToHom hQa.symm) ≫ (f.naturality (p ≫ u)).hom.toNatTrans.app idB ≫
            (Z.map (p ≫ u)).toFunctor.map α.hom ≫ (g.naturality (p ≫ u)).inv.toNatTrans.app idB ≫
            (g.app V).toFunctor.map (eqToHom hQa)) ≫ (g.naturality u).hom.toNatTrans.app a
      have hlhs : (f.naturality u).hom.toNatTrans.app a ≫
          (Z.map u).toFunctor.map ((f.app U).toFunctor.map (eqToHom hPa.symm) ≫
            (f.naturality p).hom.toNatTrans.app idB ≫ (Z.map p).toFunctor.map α.hom ≫
            (g.naturality p).inv.toNatTrans.app idB ≫ (g.app U).toFunctor.map (eqToHom hPa)) =
          (f.app V).toFunctor.map (eqToHom hQa.symm) ≫ (f.naturality (p ≫ u)).hom.toNatTrans.app idB ≫
            (Z.map (p ≫ u)).toFunctor.map α.hom ≫
            (Z.mapComp p u).hom.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) ≫
            (Z.map u).toFunctor.map ((g.naturality p).inv.toNatTrans.app idB) ≫
            (Z.map u).toFunctor.map ((g.app U).toFunctor.map (eqToHom hPa)) := by
        simp only [CategoryTheory.Functor.map_comp, ← Category.assoc]
        rw [← hfnat_a]
        have hstep1 : (f.app V).toFunctor.map ((P.map u).toFunctor.map (eqToHom hPa.symm)) ≫
            (f.naturality u).hom.toNatTrans.app ((P.map p).toFunctor.obj idB) ≫
            (Z.map u).toFunctor.map ((f.naturality p).hom.toNatTrans.app idB) =
            (f.app V).toFunctor.map (eqToHom hQa.symm) ≫
              (f.naturality (p ≫ u)).hom.toNatTrans.app idB ≫
              (Z.mapComp p u).hom.toNatTrans.app ((f.app ⟨op B⟩).toFunctor.obj idB) := by
          have hfa : (f.app V).toFunctor.map (eqToHom hQa.symm) ≫
              (f.app V).toFunctor.map ((P.mapComp p u).hom.toNatTrans.app idB) =
              (f.app V).toFunctor.map ((P.map u).toFunctor.map (eqToHom hPa.symm)) := by
            rw [← CategoryTheory.Functor.map_comp]
            congr 1
            exact (hsub V.as _ _).elim _ _
          rw [← hfa, Category.assoc, ← hfcomp]
        rw [Category.assoc ((f.app V).toFunctor.map _), hstep1]
        simp only [Category.assoc]
        rw [← Category.assoc ((Z.mapComp p u).hom.toNatTrans.app _), hZcomp_α]
        simp only [Category.assoc]
      rw [hlhs]
      have hrhs : (Z.mapComp p u).hom.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) ≫
          (Z.map u).toFunctor.map ((g.naturality p).inv.toNatTrans.app idB) ≫
          (Z.map u).toFunctor.map ((g.app U).toFunctor.map (eqToHom hPa)) =
          (g.naturality (p ≫ u)).inv.toNatTrans.app idB ≫
            (g.app V).toFunctor.map (eqToHom hQa) ≫
            (g.naturality u).hom.toNatTrans.app a := by
        have hg_inv_comp : (g.naturality (p ≫ u)).hom.toNatTrans.app idB ≫
            (Z.mapComp p u).hom.toNatTrans.app ((g.app ⟨op B⟩).toFunctor.obj idB) ≫
            (Z.map u).toFunctor.map ((g.naturality p).inv.toNatTrans.app idB) ≫
            (Z.map u).toFunctor.map ((g.app U).toFunctor.map (eqToHom hPa)) =
            (g.app V).toFunctor.map (eqToHom hQa) ≫ (g.naturality u).hom.toNatTrans.app a := by
          rw [← Category.assoc ((g.naturality (p ≫ u)).hom.toNatTrans.app idB), hgcomp]
          have hginv : (Z.map u).toFunctor.map ((g.naturality p).hom.toNatTrans.app idB) ≫
              (Z.map u).toFunctor.map ((g.naturality p).inv.toNatTrans.app idB) = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp]
            have h1 : (g.naturality p).hom.toNatTrans.app idB ≫
                (g.naturality p).inv.toNatTrans.app idB = 𝟙 _ :=
              (Cat.Hom.toNatIso (g.naturality p)).hom_inv_id_app idB
            rw [h1, CategoryTheory.Functor.map_id]
          rw [Category.assoc ((g.app V).toFunctor.map _),
            Category.assoc ((g.naturality u).hom.toNatTrans.app _),
            ← Category.assoc ((Z.map u).toFunctor.map ((g.naturality p).hom.toNatTrans.app idB)),
            hginv, Category.id_comp, ← hgnat_a, ← Category.assoc,
            ← CategoryTheory.Functor.map_comp]
          congr 2
          exact (hsub V.as _ _).elim _ _
        have hg_inv_hom : (g.naturality (p ≫ u)).inv.toNatTrans.app idB ≫
            (g.naturality (p ≫ u)).hom.toNatTrans.app idB = 𝟙 _ :=
          (Cat.Hom.toNatIso (g.naturality (p ≫ u))).inv_hom_id_app idB
        have hstep := congrArg ((g.naturality (p ≫ u)).inv.toNatTrans.app idB ≫ ·) hg_inv_comp
        rw [← Category.assoc, hg_inv_hom, Category.id_comp] at hstep
        exact hstep
      rw [hrhs]
      simp only [Category.assoc])

/-- 2-Yoneda uniqueness for strong transformations out of `hB B.hom = StackOver.ofAlgSpace (B.hom)`. -/
def strongTrans_iso_of_schemeStack {S : Scheme.{u}} (B : Over S)
    {Z : SchPseudofunctor.{u}}
    (f g : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))).X.toSchPseudofunctor ⟶ Z)
    (α : (f.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (g.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩) :
    f ≅ g :=
  strongTrans_iso_of_discrete
    (B := B.left)
    (P := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))).X.toSchPseudofunctor)
    (idB := ⟨⟨𝟙 B.left⟩⟩)
    (ptObj := fun _ a => a.down.as)
    (hmap := fun _ a => by
      cases a with | up a => cases a with | mk a =>
      let a' : _ ⟶ B.left := a
      change ULift.up (Discrete.mk (a' ≫ 𝟙 B.left)) = ULift.up (Discrete.mk a')
      rw [Category.comp_id])
    (hcomp := fun {_ _} u a => by
      change (a.down.as.op ≫ u.as).toLoc = (u.as.unop ≫ a.down.as).op.toLoc
      rfl)
    (heq := fun _ {a b} φ => by
      cases a with | up a => cases b with | up b =>
      have h : a.as = b.as := Discrete.eq_of_hom φ
      cases a; cases b; cases h; rfl)
    (hsub := fun _ _ _ => ⟨fun φ ψ => by cases φ; cases ψ; rfl⟩)
    f g α

end TwoYoneda

section FppfTorsorDescent

/-- An fppf `G`-torsor `π : E ⟶ U` is an epimorphism in `Over S`. -/
theorem fppfTorsor_epi {S : Scheme.{u}} {G E U B : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ U) [IsFppfGTorsor (G := G) π] {β₁ β₂ : U ⟶ B}
    (h : π ≫ β₁ = π ≫ β₂) : β₁ = β₂ := by
  apply Over.OverMorphism.ext
  have hY : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj B.left) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj B.left)
  have hS : Sieve.generate (Presieve.singleton π.left) ∈ Scheme.fppfTopology U.left :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage π.left)
  have hleft : π.left ≫ β₁.left = π.left ≫ β₂.left := congrArg Over.Hom.left h
  apply (hY _ hS).isSeparatedFor.ext
  rintro V k ⟨W, l, _, ⟨⟩, rfl⟩
  change (l ≫ π.left) ≫ β₁.left = (l ≫ π.left) ≫ β₂.left
  rw [Category.assoc, Category.assoc, hleft]

/-- Every `G`-invariant morphism `f : E ⟶ B` out of an fppf `G`-torsor `π : E ⟶ U` descends
uniquely to a morphism `β : U ⟶ B` with `π ≫ β = f`. -/
theorem fppfTorsor_descend_invariant {S : Scheme.{u}} {G E U B : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ U) [hTor : IsFppfGTorsor (G := G) π] (f : E ⟶ B)
    (hinv : γ[G, E] ≫ f = snd G E ≫ f) :
    ∃! β : U ⟶ B, π ≫ β = f := by
  have hpb : pullback.fst π.left π.left ≫ f.left = pullback.snd π.left π.left ≫ f.left := by
    apply (cancel_epi (fppfTorsorMap π hTor.actOver)).mp
    rw [← Category.assoc, ← Category.assoc]
    change (pullback.lift γ[G, E].left (snd G E).left _ ≫ pullback.fst π.left π.left) ≫ f.left =
      (pullback.lift γ[G, E].left (snd G E).left _ ≫ pullback.snd π.left π.left) ≫ f.left
    rw [pullback.lift_fst, pullback.lift_snd]
    exact congrArg Over.Hom.left hinv
  have hY : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj B.left) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj B.left)
  have hS : Sieve.generate (Presieve.singleton π.left) ∈ Scheme.fppfTopology U.left :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage π.left)
  have hsing : Presieve.IsSheafFor (yoneda.obj B.left) (Presieve.singleton π.left) :=
    (Presieve.isSheafFor_iff_generate (R := Presieve.singleton π.left) (P := yoneda.obj B.left)).mpr (hY _ hS)
  let fam : Presieve.FamilyOfElements (yoneda.obj B.left) (Presieve.singleton π.left) :=
    fun Y g hg => match hg with | Presieve.singleton.mk => f.left
  have hcompat : fam.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hcomm
    cases h₁; cases h₂
    change g₁ ≫ f.left = g₂ ≫ f.left
    let l : Z ⟶ pullback π.left π.left := pullback.lift g₁ g₂ hcomm
    calc g₁ ≫ f.left = (l ≫ pullback.fst π.left π.left) ≫ f.left := by rw [pullback.lift_fst]
      _ = l ≫ (pullback.snd π.left π.left ≫ f.left) := by rw [Category.assoc, hpb]
      _ = g₂ ≫ f.left := by rw [← Category.assoc, pullback.lift_snd]
  obtain ⟨βleft, hβleft, _⟩ := hsing fam hcompat
  have hπβ : π.left ≫ βleft = f.left := hβleft π.left Presieve.singleton.mk
  have hβw : βleft ≫ B.hom = U.hom := by
    have hYS : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj S) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S)
    apply (hYS _ hS).isSeparatedFor.ext
    rintro V k ⟨W, l, _, ⟨⟩, rfl⟩
    change (l ≫ π.left) ≫ (βleft ≫ B.hom) = (l ≫ π.left) ≫ U.hom
    rw [Category.assoc, ← Category.assoc π.left, hπβ, Over.w f, Category.assoc, Over.w π]
  let β : U ⟶ B := Over.homMk βleft hβw
  refine ⟨β, Over.OverMorphism.ext hπβ,
    fun β' hβ' => fppfTorsor_epi (G := G) π (hβ'.trans (Over.OverMorphism.ext hπβ).symm)⟩

end FppfTorsorDescent


end HodgeAtoms.Stack
