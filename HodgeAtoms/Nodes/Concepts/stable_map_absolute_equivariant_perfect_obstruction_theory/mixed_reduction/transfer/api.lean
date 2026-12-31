module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.pull_square
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance 2000] SheafOfModules.instAbelian
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The marked projection of a distinguished square on the original stack
gives a local fibre on a good pair, provided its two projections are rigid
on the cover and pullback detects isomorphisms. -/
theorem MixedLocalFibre_of_marked {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))))
    (a : EdidinGrahamStablePair (K := ℂ) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap (a.principalProjection q).left p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford (a.principalCover q).X)
    (hZ : IsDeligneMumford (a.mixed q).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (ht : IsDeligneMumford (tripDom (G := G) X.toBase))
    {W E L K : DerivedCategory (DifferentialStackModules (a.mixed q).X)}
    (u : W ⟶ L) (φ : E ⟶ K) (b : L ⟶ K)
    (hE : IsDmSmallQcoh hZ E) (hK : IsDmSmallQcoh hZ K)
    {W' E' L' K' : DerivedCategory (DifferentialStackModules X.X)}
    (dW : EquivariantActionGroupoidDescent S G hX act W' hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    (dE : EquivariantActionGroupoidDescent S G hX act E' hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    (i' : W' ⟶ E') (u' : W' ⟶ L') (φ' : E' ⟶ K') (b' : L' ⟶ K')
    (hi : IsEquivariantDerivedHom hX act dW dE i')
    (δ : K' ⟶ W'⟦(1 : ℤ)⟧)
    (hd : Triangle.mk (biprod.lift i' u') (biprod.desc φ' (-b')) δ ∈ distTriang _) :
    let c := (a.principalProjection q).left
    let F := dmStackDerivedPullback c hZ hP
    let A := dmStackDerivedPullback p hX hP
    ∀ (j : F.obj W ≅ A.obj W') (e : F.obj E ≅ A.obj E')
      (l : F.obj L ≅ A.obj L') (k : F.obj K ≅ A.obj K'),
    DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX ht j dW →
    DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX ht e dE →
    F.map u ≫ l.hom = j.hom ≫ A.map u' →
    F.map φ ≫ k.hom = e.hom ≫ A.map φ' →
    F.map b ≫ k.hom = l.hom ≫ A.map b' →
    (∀ {V} (g : W ⟶ V), IsIso (F.map g) → IsIso g) →
    (∀ f : A.obj W' ⟶ A.obj W', f ≫ A.map i' = A.map i' → f ≫ A.map u' = A.map u' → IsIso f) →
    MixedLocalFibre hZ u φ b := by
  intro c F A j e l k hw he hu hφ hb reflect rigid
  let T := (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))).X
  obtain ⟨_, _, _, y, _, x, cart⟩ := goodPairPrincipalCoverClassified T a.pair.quotient
    q a.pair.torsorObject a.classifying a.classifies
  let z : StackOver.Hom (a.mixed q) (quotientStackOver T
      (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))) :=
    @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of ℂ)))) _ _ _ _
      (StackOver.twoFibreProductFst q a.classifying) q
  let w := j.hom ≫ A.map i' ≫ e.inv
  have hpair : DmKernelPairArrowEquation c hP hZ w :=
    dmMarkedHomKernelPair c p hP hZ O j e hw he i' hi
  obtain ⟨i, hiw⟩ := ((torusTorsorDerivedHomDescent r (a.principalProjection q) hP hZ W E hE z y x cart).2 w).mpr hpair
  change F.map i = w at hiw
  have hij : F.map i ≫ e.hom = j.hom ≫ A.map i' := by rw [hiw]; simp [w]
  obtain ⟨_, hF⟩ := (dmStackDerivedPullback_isTriangulated_isLE c hZ hP).1
  obtain ⟨_, hA⟩ := (dmStackDerivedPullback_isTriangulated_isLE p hX hP).1
  have hc : i' ≫ φ' = u' ≫ b' := by
    have hh := comp_distTriang_mor_zero₁₂ _ hd
    change biprod.lift i' u' ≫ biprod.desc φ' (-b') = 0 at hh
    simpa [biprod.lift_desc, ← sub_eq_add_neg, sub_eq_zero] using hh
  have comm : i ≫ φ = u ≫ b := by
    apply (torusTorsorDerivedHomDescent r (a.principalProjection q) hP hZ W K hK z y x cart).1
    change F.map _ = F.map _
    have heq : F.map (i ≫ φ) ≫ k.hom = F.map (u ≫ b) ≫ k.hom := by
      rw [F.map_comp, F.map_comp, Category.assoc, hφ,
      ← Category.assoc, hij, Category.assoc, ← A.map_comp, hc, A.map_comp,
      Category.assoc (F.map u), hb, ← Category.assoc (F.map u), hu, Category.assoc]
    have hh := congrArg (fun x => x ≫ k.inv) heq
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hh
  have hr : ∀ f : F.obj W ⟶ F.obj W, f ≫ F.map i = F.map i → f ≫ F.map u = F.map u → IsIso f := by
    intro f h₁ h₂
    have hm : IsIso (j.inv ≫ f ≫ j.hom) := by
      apply rigid
      · rw [Category.assoc, Category.assoc, ← hij, ← Category.assoc f, h₁, hij, Iso.inv_hom_id_assoc]
      · rw [Category.assoc, Category.assoc, ← hu, ← Category.assoc f, h₂, hu, Iso.inv_hom_id_assoc]
    have eq : j.hom ≫ (j.inv ≫ f ≫ j.hom) ≫ j.inv = f := by simp
    rw [← eq]
    infer_instance
  obtain ⟨d, hdist⟩ := distinguishedSquare_of_pullback F A i u φ b comm reflect hr
    i' u' φ' b' δ hd j e l k hij hu hφ hb
  unfold MixedLocalFibre
  refine ⟨hE, hK, r, (a.mixed q).toBase, a.principalCover q, hP, a.principalProjection q,
    z, y, x, cart, w, hpair, reflect, ?_⟩
  have ht' : F.map (biprod.lift i u) =
      w ≫ F.map (biprod.inl : E ⟶ E ⊞ L) + F.map u ≫ F.map (biprod.inr : L ⟶ E ⊞ L) := by
    rw [biprod.lift_eq, F.map_add, F.map_comp, F.map_comp, hiw]
  dsimp only
  constructor
  · intro f hf
    rw [← ht'] at hf
    apply hr
    · simpa only [Category.assoc, ← F.map_comp, biprod.lift_fst] using
        congrArg (fun z => z ≫ F.map biprod.fst) hf
    · simpa only [Category.assoc, ← F.map_comp, biprod.lift_snd] using
        congrArg (fun z => z ≫ F.map biprod.snd) hf
  · rw [← ht']
    exact ⟨F.map d ≫ (F.commShiftIso (1 : ℤ)).hom.app W, F.map_distinguished _ hdist⟩

end HodgeAtoms
