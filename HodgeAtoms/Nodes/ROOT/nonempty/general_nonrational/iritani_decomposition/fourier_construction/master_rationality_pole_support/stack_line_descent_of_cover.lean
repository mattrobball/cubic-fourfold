module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.line_complement_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.line_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A single flat, locally of finite presentation, surjective morphism in `CoGrothendieck`
generates a covering sieve in the big fppf topology of the stack. -/
private theorem sieve_generate_singleton_mem_bigFlat {Z : StackInGroupoids.{u}}
    {w y : Z.toSchPseudofunctor.CoGrothendieck} (p : w ⟶ y)
    [Flat p.base] [LocallyOfFinitePresentation p.base] [Surjective p.base] :
    Sieve.generate (Presieve.singleton p) ∈
      (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology y := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
    Presieve.map_singleton]
  exact Precoverage.generate_mem_toGrothendieck
    (Scheme.Hom.singleton_mem_fppfPrecoverage p.base)

/-- Pulling back a `Z`-object along an fppf covering map on the base scheme gives a lift
covering the target object. -/
private theorem pullback_fppf_lift {Z : StackInGroupoids.{u}}
    {w y w' y' : Z.toSchPseudofunctor.CoGrothendieck}
    (p : w ⟶ y) (p' : w' ⟶ y') (f : y' ⟶ y)
    [Flat p.base] [LocallyOfFinitePresentation p.base] [Surjective p.base]
    [Flat p'.base] [LocallyOfFinitePresentation p'.base] [Surjective p'.base] :
    ∃ (z : Z.toSchPseudofunctor.CoGrothendieck) (r₁ : z ⟶ w) (r₂ : z ⟶ w'),
      r₁ ≫ p = r₂ ≫ p' ≫ f ∧
      Flat (r₂ ≫ p').base ∧ LocallyOfFinitePresentation (r₂ ≫ p').base ∧
        Surjective (r₂ ≫ p').base := by
  let E := pullback p.base (p'.base ≫ f.base)
  let q₁ : E ⟶ w.base := pullback.fst p.base (p'.base ≫ f.base)
  let q₂ : E ⟶ w'.base := pullback.snd p.base (p'.base ≫ f.base)
  have hcond : q₁ ≫ p.base = q₂ ≫ p'.base ≫ f.base := pullback.condition
  have hFlat : Flat q₂ :=
    MorphismProperty.of_isPullback (P := @Flat)
      (IsPullback.of_hasPullback p.base (p'.base ≫ f.base)) inferInstance
  have hLfp : LocallyOfFinitePresentation q₂ :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (IsPullback.of_hasPullback p.base (p'.base ≫ f.base)) inferInstance
  have hSurj : Surjective q₂ :=
    MorphismProperty.of_isPullback (P := @Surjective)
      (IsPullback.of_hasPullback p.base (p'.base ≫ f.base)) inferInstance
  let z : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨E, (Z.toSchPseudofunctor.map q₂.op.toLoc).toFunctor.obj w'.fiber⟩
  let r₂ : z ⟶ w' := ⟨q₂, 𝟙 _⟩
  have hbase : q₁ ≫ p.base = (r₂ ≫ p' ≫ f).base := hcond
  obtain ⟨r₁, -, hr₁eq⟩ :=
    StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid (r₂ ≫ p' ≫ f) p q₁ hbase
  refine ⟨z, r₁, r₂, hr₁eq, ?_, ?_, ?_⟩
  · change Flat (q₂ ≫ p'.base); infer_instance
  · change LocallyOfFinitePresentation (q₂ ≫ p'.base); infer_instance
  · change Surjective (q₂ ≫ p'.base); infer_instance

/-- Given a rank-one `StackFiniteLocallyFreeModule` `L` on a stack `Z` and an fppf covering
test object `uObj` carrying an overlap-compatible section `sU` that does not vanish at any
field-valued point of `uObj`, `L` is isomorphic to the trivial line `stackFiniteLocallyFree_unit Z`. -/
theorem stackFiniteLocallyFree_iso_unit_of_fppf_cover_section {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z)
    (hL : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (uObj : Z.toSchPseudofunctor.CoGrothendieck)
    (hcov : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      ∃ (w : Z.toSchPseudofunctor.CoGrothendieck) (p : w ⟶ y) (_ : w ⟶ uObj),
        Flat p.base ∧ LocallyOfFinitePresentation p.base ∧ Surjective p.base)
    (sU : L.carrier.val.obj (op uObj))
    (hcompat : ∀ (w : Z.toSchPseudofunctor.CoGrothendieck) (a₁ a₂ : w ⟶ uObj),
      L.carrier.val.map a₁.op sU = L.carrier.val.map a₂.op sU)
    (hnz : ∀ (K : Type u) [Field K] (f : Spec (CommRingCat.of K) ⟶ uObj.base),
      L.carrier.val.map
        (Quiver.Hom.op (⟨f, 𝟙 _⟩ : (⟨Spec (CommRingCat.of K),
          (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj uObj.fiber⟩ :
            Z.toSchPseudofunctor.CoGrothendieck) ⟶ uObj)) sU ≠ 0) :
    Nonempty (L.carrier ≅ (stackFiniteLocallyFree_unit Z).carrier) := by
  let J := (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)
  let F : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u :=
    L.carrier.val.presheaf ⋙ forget AddCommGrpCat
  have hFcomp : ∀ {x y z : Z.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ y) (b : y ⟶ z)
      (v : L.carrier.val.obj (op z)),
      L.carrier.val.map a.op (L.carrier.val.map b.op v) = L.carrier.val.map (a ≫ b).op v := by
    intro x y z a b v
    exact (ConcreteCategory.congr_hom (F.map_comp b.op a.op) v).symm
  have hFzero : ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ y),
      L.carrier.val.map a.op (0 : L.carrier.val.obj (op y)) = 0 := by
    intro x y a
    exact map_zero (L.carrier.val.presheaf.map a.op).hom
  have hF : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (S : Sieve y),
      S ∈ J y → Presieve.IsSheafFor F S.arrows := by
    intro y S hS
    have hcomp : Presheaf.IsSheaf J F :=
      Presheaf.isSheaf_comp_of_isSheaf J L.carrier.val.presheaf (forget AddCommGrpCat)
        L.carrier.isSheaf
    exact (isSheaf_iff_isSheaf_of_type J F).mp hcomp S hS
  -- Glue `sU` uniquely on every test object `y`.
  have hglue : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      ∃ s : L.carrier.val.obj (op y),
        ∀ (w : Z.toSchPseudofunctor.CoGrothendieck) (p : w ⟶ y) (a : w ⟶ uObj),
          L.carrier.val.map p.op s = L.carrier.val.map a.op sU := by
    intro y
    obtain ⟨w₀, p₀, a₀, hflat₀, hlfp₀, hsurj₀⟩ := hcov y
    let S₀ : Sieve y := Sieve.generate (Presieve.singleton p₀)
    have hS₀ : S₀ ∈ J y := sieve_generate_singleton_mem_bigFlat p₀
    let fam : Presieve.FamilyOfElements F S₀.arrows := fun x g hg =>
      have hex : ∃ h : x ⟶ w₀, h ≫ p₀ = g := by
        rcases hg with ⟨W, h, b, hb, rfl⟩
        cases hb
        exact ⟨h, rfl⟩
      L.carrier.val.map (hex.choose ≫ a₀).op sU
    have hfam_eq : ∀ {x : Z.toSchPseudofunctor.CoGrothendieck} {g : x ⟶ y} (hg : S₀.arrows g)
        (h : x ⟶ w₀), h ≫ p₀ = g → fam g hg = L.carrier.val.map (h ≫ a₀).op sU := by
      intro x g hg h _
      dsimp only [fam]
      exact hcompat x _ (h ≫ a₀)
    have hfam_compat : fam.Compatible := by
      intro x₁ x₂ z k₁ k₂ g₁ g₂ hg₁ hg₂ _
      rcases hg₁ with ⟨_, h₁, b₁, hb₁, rfl⟩
      cases hb₁
      rcases hg₂ with ⟨_, h₂, b₂, hb₂, rfl⟩
      cases hb₂
      have hm₁ : S₀.arrows (h₁ ≫ p₀) := ⟨w₀, h₁, p₀, Presieve.singleton_self p₀, rfl⟩
      have hm₂ : S₀.arrows (h₂ ≫ p₀) := ⟨w₀, h₂, p₀, Presieve.singleton_self p₀, rfl⟩
      rw [hfam_eq hm₁ h₁ rfl, hfam_eq hm₂ h₂ rfl]
      change L.carrier.val.map k₁.op (L.carrier.val.map (h₁ ≫ a₀).op sU) =
        L.carrier.val.map k₂.op (L.carrier.val.map (h₂ ≫ a₀).op sU)
      rw [hFcomp k₁ (h₁ ≫ a₀) sU, hFcomp k₂ (h₂ ≫ a₀) sU]
      exact hcompat z (k₁ ≫ h₁ ≫ a₀) (k₂ ≫ h₂ ≫ a₀)
    obtain ⟨s, hs, -⟩ := hF y S₀ hS₀ fam hfam_compat
    refine ⟨s, fun w p a => ?_⟩
    -- Check `L.carrier.val.map p.op s = L.carrier.val.map a.op sU` by pulling back along `p₀`.
    let E := pullback p₀.base p.base
    let q₁ : E ⟶ w₀.base := pullback.fst p₀.base p.base
    let q₂ : E ⟶ w.base := pullback.snd p₀.base p.base
    have : Flat q₂ :=
      MorphismProperty.of_isPullback (P := @Flat)
        (IsPullback.of_hasPullback p₀.base p.base) hflat₀
    have : LocallyOfFinitePresentation q₂ :=
      MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
        (IsPullback.of_hasPullback p₀.base p.base) hlfp₀
    have : Surjective q₂ :=
      MorphismProperty.of_isPullback (P := @Surjective)
        (IsPullback.of_hasPullback p₀.base p.base) hsurj₀
    let z : Z.toSchPseudofunctor.CoGrothendieck :=
      ⟨E, (Z.toSchPseudofunctor.map q₂.op.toLoc).toFunctor.obj w.fiber⟩
    let r₂ : z ⟶ w := ⟨q₂, 𝟙 _⟩
    obtain ⟨r₁, -, hr₁eq⟩ :=
      StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid (r₂ ≫ p) p₀ q₁ pullback.condition
    let Sw : Sieve w := Sieve.generate (Presieve.singleton r₂)
    have hSw : Sw ∈ J w := sieve_generate_singleton_mem_bigFlat r₂
    refine (hF w Sw hSw).isSeparatedFor
      (fun _ g _ => F.map g.op (L.carrier.val.map p.op s)) _ _ (fun _ _ _ => rfl) ?_
    intro x g hg
    rcases hg with ⟨_, h, b, hb, rfl⟩
    cases hb
    have hlhs : F.map (h ≫ r₂).op (L.carrier.val.map p.op s) =
        L.carrier.val.map ((h ≫ r₁) ≫ p₀).op s := by
      change L.carrier.val.map (h ≫ r₂).op (L.carrier.val.map p.op s) = _
      rw [hFcomp (h ≫ r₂) p s]
      have heq : (h ≫ r₂) ≫ p = (h ≫ r₁) ≫ p₀ := by
        rw [Category.assoc, Category.assoc, hr₁eq]
      rw [heq]
    have hrhs : F.map (h ≫ r₂).op (L.carrier.val.map a.op sU) =
        L.carrier.val.map (h ≫ r₂ ≫ a).op sU := by
      change L.carrier.val.map (h ≫ r₂).op (L.carrier.val.map a.op sU) = _
      rw [hFcomp (h ≫ r₂) a sU, Category.assoc]
    dsimp only
    rw [hlhs, hrhs]
    have hmemS₀ : S₀.arrows ((h ≫ r₁) ≫ p₀) :=
      ⟨w₀, h ≫ r₁, p₀, Presieve.singleton_self p₀, rfl⟩
    have h1 : L.carrier.val.map ((h ≫ r₁) ≫ p₀).op s = fam ((h ≫ r₁) ≫ p₀) hmemS₀ :=
      hs ((h ≫ r₁) ≫ p₀) hmemS₀
    rw [h1, hfam_eq hmemS₀ (h ≫ r₁) rfl]
    exact hcompat x (h ≫ r₂ ≫ a) ((h ≫ r₁) ≫ a₀)
  choose s hs using hglue
  -- Naturality of `s`.
  have hs_nat : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      L.carrier.val.map f.op (s y) = s y' := by
    intro y' y f
    obtain ⟨w, p, a, hflat, hlfp, hsurj⟩ := hcov y
    obtain ⟨w', p', a', hflat', hlfp', hsurj'⟩ := hcov y'
    obtain ⟨z, r₁, r₂, hcomm, hflatZ, hlfpZ, hsurjZ⟩ := pullback_fppf_lift p p' f
    let Sy' : Sieve y' := Sieve.generate (Presieve.singleton (r₂ ≫ p'))
    have hSy' : Sy' ∈ J y' := sieve_generate_singleton_mem_bigFlat (r₂ ≫ p')
    refine (hF y' Sy' hSy').isSeparatedFor
      (fun _ g _ => F.map g.op (L.carrier.val.map f.op (s y))) _ _ (fun _ _ _ => rfl) ?_
    intro x g hg
    rcases hg with ⟨_, h, b, hb, rfl⟩
    cases hb
    have h1 : F.map (h ≫ r₂ ≫ p').op (L.carrier.val.map f.op (s y)) =
        L.carrier.val.map ((h ≫ r₁) ≫ p).op (s y) := by
      change L.carrier.val.map (h ≫ r₂ ≫ p').op (L.carrier.val.map f.op (s y)) = _
      rw [hFcomp (h ≫ r₂ ≫ p') f (s y)]
      have heq : (h ≫ r₂ ≫ p') ≫ f = (h ≫ r₁) ≫ p := by
        rw [Category.assoc, Category.assoc, Category.assoc, ← hcomm]
      rw [heq]
    have h2 : F.map (h ≫ r₂ ≫ p').op (s y') = L.carrier.val.map (h ≫ r₂ ≫ a').op sU := by
      change L.carrier.val.map (h ≫ r₂ ≫ p').op (s y') = _
      have heq : h ≫ r₂ ≫ p' = (h ≫ r₂) ≫ p' := (Category.assoc _ _ _).symm
      rw [heq, hs y' x ((h ≫ r₂) ≫ p') (h ≫ r₂ ≫ a')]
    dsimp only
    rw [h1, h2, hs y x ((h ≫ r₁) ≫ p) ((h ≫ r₁) ≫ a)]
    exact hcompat x (h ≫ r₂ ≫ a') ((h ≫ r₁) ≫ a)
  -- Turn the compatible section `s` into a morphism `(stackFiniteLocallyFree_unit Z).carrier ⟶ L.carrier`.
  let sec : L.carrier.val.sections :=
    ⟨fun y => s y.unop, fun {y y'} f => hs_nat f.unop⟩
  let ψPre : _root_.PresheafOfModules.unit R.obj ⟶ L.carrier.val :=
    (_root_.PresheafOfModules.unitHomEquiv L.carrier.val).symm sec
  let ψ : SheafOfModules.unit R ⟶ L.carrier := ⟨ψPre⟩
  obtain ⟨eUnit⟩ := stackFiniteLocallyFree_unit_carrierIso Z
  let φ : (stackFiniteLocallyFree_unit Z).carrier ⟶ L.carrier := eUnit.hom ≫ ψ
  -- Check `stackFiniteLocallyFree_pullbackHom φ y` is an isomorphism for every `y`.
  have hIso : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      IsIso (stackFiniteLocallyFree_pullbackHom φ y) := by
    intro y
    apply finiteLocallyFree_isIso_of_ne_zero_fieldPoints _ _
      (stackFiniteLocallyFree_unit_rank Z y) (hL y)
    intro K _ f hzero
    let SK := Spec (CommRingCat.of K)
    let yK : Z.toSchPseudofunctor.CoGrothendieck :=
      ⟨SK, (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y.fiber⟩
    let q : yK ⟶ y := ⟨f, 𝟙 _⟩
    let oneR : R.obj.obj (op yK) := 1
    let oneK : (stackFiniteLocallyFree_unit Z).carrier.val.obj (op yK) :=
      eUnit.inv.val.app (op yK) oneR
    let sK : Γ((Scheme.Modules.pullback q.base).obj
        ((stackFiniteLocallyFree_unit Z).pullback y).obj, ⊤) :=
      ((stackFiniteLocallyFree_unit Z).pullbackIso y).hom.app (op (Over.mk q)) oneK
    have happ := stackFiniteLocallyFree_pullbackHom_arrowApp φ q sK
    have hlhs : ((Scheme.Modules.pullback q.base).map
        (stackFiniteLocallyFree_pullbackHom φ y).hom).app ⊤ sK = 0 := by
      have hmap := FiniteLocallyFreeSheaf.pullback_map_hom f (stackFiniteLocallyFree_pullbackHom φ y)
      have hhom0 : ((FiniteLocallyFreeSheaf.pullback f).map
          (stackFiniteLocallyFree_pullbackHom φ y)).hom = 0 :=
        congrArg (fun m => m.hom) hzero
      rw [hmap] at hhom0
      have h0 : (Scheme.Modules.pullback f).map (stackFiniteLocallyFree_pullbackHom φ y).hom = 0 := by
        have h1 := congrArg (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f _).symm ≫ ·) hhom0
        simp only [Limits.comp_zero, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h1
        have h2 := congrArg (· ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f _)) h1
        simp only [Limits.zero_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
        exact h2
      change ((Scheme.Modules.pullback f).map (stackFiniteLocallyFree_pullbackHom φ y).hom).app ⊤ sK = 0
      rw [h0]
      rfl
    have hinv_cancel : ((stackFiniteLocallyFree_unit Z).pullbackIso y).inv.app (op (Over.mk q)) sK = oneK :=
      congrArg (fun α => α.app (op (Over.mk q)) oneK)
        ((stackFiniteLocallyFree_unit Z).pullbackIso y).hom_inv_id
    rw [hlhs, hinv_cancel] at happ
    have hφ0 : φ.val.app (op yK) oneK = 0 := by
      have h2 := congrArg ((L.pullbackIso y).inv.app (op (Over.mk q))) happ.symm
      have hzero_map : ((L.pullbackIso y).inv.app (op (Over.mk q))) 0 = 0 :=
        map_zero ((L.pullbackIso y).inv.app (op (Over.mk q))).hom
      have hcancel := congrArg (fun α => α.app (op (Over.mk q)) (φ.val.app (op yK) oneK))
        (L.pullbackIso y).hom_inv_id
      exact hcancel.symm.trans (h2.trans hzero_map)
    have hsyK0 : s yK = 0 := by
      have h1 : φ.val.app (op yK) oneK = ψPre.app (op yK) oneR := by
        have hcancel : eUnit.hom.val.app (op yK) oneK = oneR :=
          congrArg (fun α => α.val.app (op yK) oneR) eUnit.inv_hom_id
        change ψPre.app (op yK) (eUnit.hom.val.app (op yK) oneK) = ψPre.app (op yK) oneR
        rw [hcancel]
      have h2 : ψPre.app (op yK) oneR = s yK := by
        have hu := _root_.PresheafOfModules.unitHomEquiv_apply_coe L.carrier.val ψPre (op yK)
        rw [Equiv.apply_symm_apply] at hu
        exact hu.symm
      rw [← h2, ← h1]
      exact hφ0
    -- Lift `yK` to `uObj` via `hcov yK` and evaluate at a residue-field point of the cover.
    obtain ⟨w, p, a, _, _, hsurj⟩ := hcov yK
    have hneK : Nonempty SK := inferInstance
    obtain ⟨k0⟩ := hneK
    obtain ⟨pt, _⟩ := hsurj.surj k0
    let K' := w.base.residueField pt
    let ι : Spec (CommRingCat.of K') ⟶ w.base := w.base.fromSpecResidueField pt
    let zK' : Z.toSchPseudofunctor.CoGrothendieck :=
      ⟨Spec (CommRingCat.of K'), (Z.toSchPseudofunctor.map ι.op.toLoc).toFunctor.obj w.fiber⟩
    let j : zK' ⟶ w := ⟨ι, 𝟙 _⟩
    have h0' : L.carrier.val.map (j ≫ a).op sU = 0 := by
      rw [← hs yK zK' (j ≫ p) (j ≫ a), hsyK0]
      exact hFzero (j ≫ p)
    -- Compare `j ≫ a` with the canonical pullback arrow `⟨ι ≫ a.base, 𝟙 _⟩ : z' ⟶ uObj`.
    let z' : Z.toSchPseudofunctor.CoGrothendieck :=
      ⟨Spec (CommRingCat.of K'),
        (Z.toSchPseudofunctor.map (ι ≫ a.base).op.toLoc).toFunctor.obj uObj.fiber⟩
    let j' : z' ⟶ uObj := ⟨ι ≫ a.base, 𝟙 _⟩
    obtain ⟨e, -, hecomp⟩ :=
      StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid j' (j ≫ a) (𝟙 _) (by simp [j, j'])
    have h0'' : L.carrier.val.map j'.op sU = 0 := by
      rw [← hecomp, ← hFcomp e (j ≫ a) sU, h0']
      exact hFzero e
    exact hnz K' (ι ≫ a.base) h0''
  obtain ⟨eIso⟩ := stackFiniteLocallyFree_carrierIso_of_isIso φ hIso
  exact ⟨eIso.symm⟩

end HodgeAtoms.Stack
