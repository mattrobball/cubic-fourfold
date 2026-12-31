module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws

public section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_dualPair
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (c : RelativeConeEmbeddingChart p)
    {N₀ N : StackFiniteLocallyFreeModule X} (g : N₀.carrier ⟶ N.carrier) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject c).object
    let V := op (Over.mk (𝟙 Z))
    let D := SheafOfModules.restrictScalars (structureSheafComparison X).hom
    let L := fun M => D.obj (stackFiniteLocallyFree_toEtale M)
    let j := Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)
    ∀ (k : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤))
      (_ : ∀ M : StackFiniteLocallyFreeModule X,
        ∃ e : (L M).val.obj (op Z) ≃+ M.carrier.val.obj (op c.point),
          (∀ (r : R.obj.obj (op Z)) x, e (r • x) = k r • e x) ∧
          ∀ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier Z),
            e (stackFiniteLocallyFree_toEtaleSection M (op Z) t) = t.1 j)
      {Y Y₀ : SheafOfModules.{1} (ringCatSheaf R)} (d : Y ⟶ Y₀)
      (b : L N ≅ Y.dual) (b₀ : L N₀ ≅ Y₀.dual)
      (_ : D.map (stackFiniteLocallyFree_toEtaleMap g) ≫ b.hom =
        b₀.hom ≫ (MonoidalClosed.pre d).app (SheafOfModules.unit (ringCatSheaf R)))
      {n m : ℕ}
      (ι : Fin n → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
      (π : Fin n → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
      (_ : ∑ i, π i ≫ ι i = 𝟙 _)
      (ι₀ : Fin m → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y₀.over Z))
      (π₀ : Fin m → (Y₀.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
      (_ : ∑ i, π₀ i ≫ ι₀ i = 𝟙 _)
      {A B : Type} [AddCommGroup A] [Module Γ(c.U, ⊤) A] [AddCommGroup B] [Module Γ(c.U, ⊤) B]
      (a : Y.val.obj (op Z) ≃+ A) (a₀ : Y₀.val.obj (op Z) ≃+ B)
      (_ : ∀ (r : R.obj.obj (op Z)) x, a (r • x) = k r • a x)
      (_ : ∀ (r : R.obj.obj (op Z)) x, a₀ (r • x) = k r • a₀ x)
      (δ : A →ₗ[Γ(c.U, ⊤)] B) (_ : ∀ y, δ (a y) = a₀ (d.val.app (op Z) y)),
      ∃ (l : N.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) A)
        (l₀ : N₀.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) B),
        (∀ x y, l (g.val.app (op c.point) x) y = l₀ x (δ y)) ∧
        ∀ {n : ℕ}
      (ι : Fin n → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
      (π : Fin n → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
      (_ : ∑ i, π i ≫ ι i = 𝟙 _)
      (t : Fin n → Y.val.obj (op Z))
      (u : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z))
      (s : Fin n → N.carrier.val.obj (op c.point))
      (_ : ∀ i, (ι i).val.app V (1 : R.obj.obj (op Z)) = t i)
      (_ : ∀ i h, evaluateSheafDualSection R Y Z (t h)
          (b.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (u i))) =
        (π i).val.app V ((ι h).val.app V (1 : R.obj.obj (op Z))))
      (_ : ∀ i, (u i).1 j = s i),
        ∀ y, ∑ i, l (s i) y • a (t i) = y := by
  intro R Z V D L j k hk Y Y₀ d b b₀ hg n m ι π h ι₀ π₀ h₀
  intro A B _ _ _ _ a a₀ ha ha₀ δ hδ
  obtain ⟨e, he, es⟩ := hk N
  obtain ⟨f, hf, fs⟩ := hk N₀
  obtain ⟨l, hl⟩ := regularSpecialization_chartDuality c N Y b ι π h k a e ha he
  obtain ⟨l₀, hl₀⟩ := regularSpecialization_chartDuality c N₀ Y₀ b₀ ι₀ π₀ h₀ k a₀ f ha₀ hf
  refine ⟨l, l₀, ?_, ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := f.surjective x
    obtain ⟨y, rfl⟩ := a.surjective y
    rw [← regularSpecialization_chartEvalMap c g e f es fs x, hl, hδ, hl₀]
    have eq := congrArg (fun z => z.val.app (op Z) x) hg
    refine congrArg k ((congrArg (evaluateSheafDualSection R Y Z y) eq).trans ?_)
    exact evaluateSheafDualSection_pre d y (b₀.hom.val.app (op Z) x)
  · intro n ι π h t u s ht hu hs
    refine regularSpecialization_markedBasis ι π h k a ha t (fun i => l (s i)) ht ?_
    intro i r
    have eq := (es (u i)).trans (hs i)
    rw [← eq, hl, hu, ht]

open TauCeti.AlgebraicGeometry.Spaces
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_pairPointUnique
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (c : RelativeConeEmbeddingChart p) :
    let Z := (normalSheafChartEtaleObject c).object
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    let trivialChart := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
    let opensSite := zariskiRestrictionSiteFunctor (schemeStack c.U).toSchPseudofunctor c.U trivialChart.v trivialChart.isEtale
    let T := opensSite.obj ⊤
    let good := fun pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op T) =>
      ∃ f : ((sliceChartFunctor hX Z).obj T).left ⟶ Z,
        f = ((sliceChartFunctor hX Z).obj T).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
        ∀ (Q : Scheme.{0}ᵒᵖ) (z : T.V.obj.obj Q),
          HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
            (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)
    ∀ pt qt, good pt → good qt → pt = qt := by
  intro Z hU trivialChart opensSite T good
  rintro ⟨f, a⟩ ⟨g, b⟩ ⟨_, rfl, hf, ha⟩ ⟨_, eq, hg, hb⟩
  dsimp only at hf hg
  subst_vars
  suffices a = b by subst b; rfl
  suffices a.symm = b.symm from congrArg Iso.symm this
  apply Iso.ext
  ext ⟨Q⟩ ⟨⟨z⟩⟩
  have h := (ha Q z).trans (hb Q z).symm
  simp only [Pseudofunctor.StrongTrans.isoApp_hom] at h
  exact eq_of_heq h

end HodgeAtoms.Stack
