module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

/-!
# Separation half of étale descent for the section-pair presheaf

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPairPresheaf_coverSeparated` (stated there over `Spec ℂ` at universe 0; nothing in it uses
the complex numbers): two section-pairs on the base change of an étale covering sieve that
restrict equally are equal.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Two section-pairs that restrict equally along the pullback of an étale covering sieve
agree. -/
@[blueprint "def.stack_layer.users.relative_duality.cover_separated"]
theorem sectionPairPresheaf_coverSeparated {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {U W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (f : W ⟶ U) (R : Presieve U)
    (hR : R ∈ etalePrecoverage X'.toSchPseudofunctor U) :
    Presieve.IsSeparatedFor (sectionPairPresheaf g V hX hX')
      ((Sieve.generate R).pullback f).arrows := by
  intro x s₁ s₂ hs₁ hs₂
  rcases s₁ with ⟨φ₁, η₁⟩
  rcases s₂ with ⟨φ₂, η₂⟩
  have hres : ∀ {Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (k : Z ⟶ W),
      ((Sieve.generate R).pullback f).arrows k →
      (sectionPairPresheaf g V hX hX').map k.op ⟨φ₁, η₁⟩ =
        (sectionPairPresheaf g V hX hX').map k.op ⟨φ₂, η₂⟩ :=
    fun k hk => (hs₁ k hk).trans (hs₂ k hk).symm
  have hφ_comp : ∀ {Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (k : Z ⟶ W),
      ((Sieve.generate R).pullback f).arrows k → k.φ ≫ φ₁ = k.φ ≫ φ₂ :=
    fun k hk => congrArg Sigma.fst (hres k hk)
  have hlift_of_mem : ∀ {S : Scheme.{u}} {w : W.V.obj.obj (op S)} {S' : Scheme.{u}} {u : S' ⟶ S},
      (⨆ (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (k : Z ⟶ W)
        (_hk : ((Sieve.generate R).pullback f) k),
        Presheaf.imageSieve (EtaleSiteHom.φ k).hom w).arrows u →
      ∃ (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (k : Z ⟶ W)
        (_hk : ((Sieve.generate R).pullback f).arrows k) (z : Z.V.obj.obj (op S')),
        k.φ.hom.app (op S') z = W.V.obj.map u.op w := by
    intro S w S' u hu
    change (⨆ (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (k : Z ⟶ W)
      (_hk : ((Sieve.generate R).pullback f) k),
      Presheaf.imageSieve (EtaleSiteHom.φ k).hom w) u at hu
    simp only [iSup, Sieve.sSup_apply, Set.mem_range] at hu
    rcases hu with ⟨_, ⟨Z, rfl⟩, hu⟩
    simp only [Sieve.sSup_apply, Set.mem_range] at hu
    rcases hu with ⟨_, ⟨k, rfl⟩, hu⟩
    simp only [Sieve.sSup_apply, Set.mem_range] at hu
    rcases hu with ⟨_, ⟨hk, rfl⟩, z, hz⟩
    exact ⟨Z, k, hk, z, hz⟩
  have hφ : φ₁ = φ₂ := by
    ext T w
    cases T with | op S =>
    let Jw : Sieve S :=
      ⨆ (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (k : Z ⟶ W)
        (_hk : ((Sieve.generate R).pullback f) k),
        Presheaf.imageSieve (EtaleSiteHom.φ k).hom w
    have hJw : Jw ∈ Scheme.fppfTopology S :=
      testSchemeCoverLocalLifting X'.toSchPseudofunctor f R hR S w
    have hsep : Presieve.IsSeparatedFor V.V.obj Jw.arrows := by
      have hsh := (isSheaf_iff_isSheaf_of_type _ _).1 V.V.property.isSheaf
      exact (hsh Jw hJw).isSeparatedFor
    apply hsep.ext
    intro S' u hu
    obtain ⟨Z, k, hk, z, hz⟩ := hlift_of_mem hu
    calc V.V.obj.map u.op (φ₁.hom.app (op S) w)
        = φ₁.hom.app (op S') (W.V.obj.map u.op w) := (NatTrans.naturality_apply φ₁.hom u.op w).symm
      _ = φ₁.hom.app (op S') (k.φ.hom.app (op S') z) := by rw [← hz]
      _ = (k.φ ≫ φ₁).hom.app (op S') z := rfl
      _ = (k.φ ≫ φ₂).hom.app (op S') z := by rw [hφ_comp k hk]
      _ = φ₂.hom.app (op S') (k.φ.hom.app (op S') z) := rfl
      _ = φ₂.hom.app (op S') (W.V.obj.map u.op w) := by rw [hz]
      _ = V.V.obj.map u.op (φ₂.hom.app (op S) w) := NatTrans.naturality_apply φ₂.hom u.op w
  subst hφ
  congr 1
  have hη_lift : ∀ {Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (k : Z ⟶ W),
      ((Sieve.generate R).pullback f).arrows k →
      ∀ (T : Scheme.{u}ᵒᵖ) (z : Z.V.obj.obj T),
        (η₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (k.φ.hom.app T z))) =
          (η₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (k.φ.hom.app T z))) := by
    intro Z k hk T z
    have hiso := eq_of_heq (Sigma.ext_iff.1 (hres k hk)).2
    have happ := congrArg (fun e => (e.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z))) hiso
    change (η₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (k.φ.hom.app T z))) ≫
        ((g.app ⟨T⟩).toFunctor.mapIso (k.α T z).symm).hom =
      (η₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (k.φ.hom.app T z))) ≫
        ((g.app ⟨T⟩).toFunctor.mapIso (k.α T z).symm).hom at happ
    exact (cancel_mono ((g.app ⟨T⟩).toFunctor.mapIso (k.α T z).symm).hom).1 happ
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  rcases T with ⟨T⟩
  cases T with | op S =>
  apply Cat.Hom₂.ext
  ext x
  rcases x with ⟨⟨w⟩⟩
  let F₁ : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom φ₁.hom) V.v
  let F₂ : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp W.v g
  let M := (F₁.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk w))
  let N := (F₂.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk w))
  let α₁ : M ⟶ N := (η₁.hom.as.app ⟨op S⟩).toNatTrans.app (ULift.up (Discrete.mk w))
  let α₂ : M ⟶ N := (η₂.hom.as.app ⟨op S⟩).toNatTrans.app (ULift.up (Discrete.mk w))
  change α₁ = α₂
  let Jw : Sieve S :=
    ⨆ (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (k : Z ⟶ W)
      (_hk : ((Sieve.generate R).pullback f) k),
      Presheaf.imageSieve (EtaleSiteHom.φ k).hom w
  have hJw : Jw ∈ Scheme.fppfTopology S :=
    testSchemeCoverLocalLifting X'.toSchPseudofunctor f R hR S w
  have hpull : ∀ {S' : Scheme.{u}} (u : S' ⟶ S), Jw.arrows u →
      (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map α₁ =
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map α₂ := by
    intro S' u hu
    obtain ⟨Z, k, hk, z, hz⟩ := hlift_of_mem hu
    have hn₁ := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk w)))
      (η₁.hom.as.naturality u.op.toLoc).symm
    have hn₂ := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk w)))
      (η₂.hom.as.naturality u.op.toLoc).symm
    change (F₁.naturality u.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk w)) ≫
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map α₁ =
      (η₁.hom.as.app ⟨op S'⟩).toNatTrans.app (ULift.up (Discrete.mk (W.V.obj.map u.op w))) ≫
        (F₂.naturality u.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk w)) at hn₁
    change (F₁.naturality u.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk w)) ≫
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map α₂ =
      (η₂.hom.as.app ⟨op S'⟩).toNatTrans.app (ULift.up (Discrete.mk (W.V.obj.map u.op w))) ≫
        (F₂.naturality u.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk w)) at hn₂
    have h12 : (η₁.hom.as.app ⟨op S'⟩).toNatTrans.app (ULift.up (Discrete.mk (W.V.obj.map u.op w))) =
        (η₂.hom.as.app ⟨op S'⟩).toNatTrans.app (ULift.up (Discrete.mk (W.V.obj.map u.op w))) := by
      rw [← hz]
      exact hη_lift k hk (op S') z
    have hEq : (F₁.naturality u.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk w)) ≫
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map α₁ =
      (F₁.naturality u.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk w)) ≫
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map α₂ := by
      rw [hn₁, hn₂, h12]
    have heq' : ((Cat.Hom.toNatIso (F₁.naturality u.op.toLoc)).app (ULift.up (Discrete.mk w))).hom ≫
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map α₁ =
      ((Cat.Hom.toNatIso (F₁.naturality u.op.toLoc)).app (ULift.up (Discrete.mk w))).hom ≫
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map α₂ := hEq
    exact (cancel_epi ((Cat.Hom.toNatIso (F₁.naturality u.op.toLoc)).app (ULift.up (Discrete.mk w))).hom).1 heq'
  have : X.toSchPseudofunctor.IsPrestack Scheme.fppfTopology := X.isStack.toIsPrestack
  have hsh := (isSheaf_iff_isSheaf_of_type _ _).1
    (Pseudofunctor.IsPrestack.isSheaf (F := X.toSchPseudofunctor) Scheme.fppfTopology M N)
  let Jover : Sieve (Over.mk (𝟙 S)) := (Sieve.overEquiv (Over.mk (𝟙 S))).symm Jw
  have hJover : Jover ∈ (Scheme.fppfTopology.over S) (Over.mk (𝟙 S)) :=
    Scheme.fppfTopology.overEquiv_symm_mem_over (Over.mk (𝟙 S)) Jw hJw
  have hsep := (hsh Jover hJover).isSeparatedFor
  apply (Pseudofunctor.presheafHomObjHomEquiv (F := X.toSchPseudofunctor)).injective
  apply hsep.ext
  intro A p hp
  have hp' : Jw.arrows p.left := (Sieve.overEquiv_symm_iff (Y := Over.mk (𝟙 S)) Jw p).1 hp
  have hmap_eq : (X.toSchPseudofunctor.map p.left.op.toLoc).toFunctor.map
      (Pseudofunctor.presheafHomObjHomEquiv (F := X.toSchPseudofunctor) α₁) =
    (X.toSchPseudofunctor.map p.left.op.toLoc).toFunctor.map
      (Pseudofunctor.presheafHomObjHomEquiv (F := X.toSchPseudofunctor) α₂) := by
    let eM : (X.toSchPseudofunctor.map (Over.mk (𝟙 S)).hom.op.toLoc).toFunctor.obj M ⟶ M :=
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId { as := op S })).symm.app M).inv
    let eN : N ⟶ (X.toSchPseudofunctor.map (Over.mk (𝟙 S)).hom.op.toLoc).toFunctor.obj N :=
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId { as := op S })).symm.app N).hom
    change (X.toSchPseudofunctor.map p.left.op.toLoc).toFunctor.map (eM ≫ α₁ ≫ eN) =
      (X.toSchPseudofunctor.map p.left.op.toLoc).toFunctor.map (eM ≫ α₂ ≫ eN)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hpull p.left hp']
  change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (Pseudofunctor.presheafHomObjHomEquiv (F := X.toSchPseudofunctor) α₁)
      p.left A.hom A.hom p.w p.w =
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (Pseudofunctor.presheafHomObjHomEquiv (F := X.toSchPseudofunctor) α₂)
      p.left A.hom A.hom p.w p.w
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  rw [hmap_eq]

end HodgeAtoms.Stack
