module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.descent_morphism_across_marked_overlap
public import HodgeAtoms.Nodes.Concepts.dm_kernel_pair_arrow_equation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.comparison
import all HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.comparison
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
/-- A change of presentation on the mixed stack preserves the overlap marking. -/
theorem dmTorsorObjectMarking_precomp {P Z : StackInGroupoids.{u}}
    {action : DmStackGroupAction (G := G) X.X X.toBase}
    {hX : IsDeligneMumford X.X}
    {hGX : IsDeligneMumford (groupSchemeActionProduct G X).X}
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (q : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X.X)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z) (O : DmTorsorActionOverlap q p action)
    {E K : DerivedCategory (DifferentialStackModules Z)}
    {U : DerivedCategory (DifferentialStackModules X.X)}
    {dU : EquivariantActionGroupoidDescent S G hX action U hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _)}
    (jE : (dmStackDerivedPullback q hZ hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj U)
    (h : DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX ht jE dU) (i : K ≅ E) :
    DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX ht
      ((dmStackDerivedPullback q hZ hP).mapIso i ≪≫ jE) dU := by
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford q q hP hZ hP
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let θ := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := P) (X := Z)
    q a q b (twoFibreProductComm.{u, u + 1} q q) hZ hP hP hR
  let ca := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p a s O.transition O.before hX hP hGX hR
  let cb := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p b action.smul O.transition O.afterAction hX hP hGX hR
  let F := dmStackDerivedPullback q hZ hP
  let A := dmStackDerivedPullback a hP hR
  let B := dmStackDerivedPullback b hP hR
  let D := dmStackDerivedPullback O.transition hGX hR
  unfold DmEquivariantTorsorObjectMarking at h ⊢
  have eq : (A.map jE.hom ≫ ca.hom.app U) ≫ D.map dU.descentIso.hom =
      θ.hom.app E ≫ B.map jE.hom ≫ cb.hom.app U := h.w
  have nat : A.map (F.map i.hom) ≫ θ.hom.app E = θ.hom.app K ≫ B.map (F.map i.hom) :=
    θ.hom.naturality i.hom
  constructor
  change (A.map (F.map i.hom ≫ jE.hom) ≫ ca.hom.app U) ≫ D.map dU.descentIso.hom =
    θ.hom.app K ≫ B.map (F.map i.hom ≫ jE.hom) ≫ cb.hom.app U
  rw [Category.assoc] at eq
  rw [A.map_comp, B.map_comp, Category.assoc, Category.assoc, eq, ← Category.assoc, nat,
    Category.assoc, Category.assoc]

end HodgeAtoms

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Read a comparison of the three arrows on a common family. The cotangent
arrows are compared in the common targets, and the source is allowed any
isomorphic two-term realization on the stage. -/
theorem mixedArrowComparisonOfRoof {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))))
    (a : EdidinGrahamStablePair (K := ℂ) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (hX : IsDeligneMumford X.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (ht : IsDeligneMumford (tripDom (G := G) X.toBase))
    {W' E' L' K' : DerivedCategory (DifferentialStackModules X.X)}
    (dW : EquivariantActionGroupoidDescent S G hX act W' hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    (dE : EquivariantActionGroupoidDescent S G hX act E' hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    (u' : W' ⟶ L') (φ' : E' ⟶ K') (b' : L' ⟶ K')
    (hZ : IsDeligneMumford (a.mixed q).X)
    {W E L K : DerivedCategory (DifferentialStackModules (a.mixed q).X)}
    (u : W ⟶ L) (φ : E ⟶ K) (b : L ⟶ K)
    (hE : IsDmSmallQcoh hZ E) (hK : IsDmSmallQcoh hZ K)
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (hp : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p)
    (hP : IsDeligneMumford (a.principalCover q).X)
    (O : DmTorsorActionOverlap (a.principalProjection q).left p act) :
    let c := (a.principalProjection q).left
    let F := dmStackDerivedPullback c hZ hP
    let A := dmStackDerivedPullback p hX hP
    ∀ (j : F.obj W ≅ A.obj W') (e : F.obj E ≅ A.obj E')
      {Lc Kc : DerivedCategory (DifferentialStackModules (a.principalCover q).X)}
      (l : F.obj L ⟶ Lc) (l' : A.obj L' ⟶ Lc) (k : F.obj K ⟶ Kc) (k' : A.obj K' ⟶ Kc)
      (_ : IsIso l) (_ : IsIso l') (_ : IsIso k) (_ : IsIso k'),
      DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX ht j dW →
      DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX ht e dE →
      F.map u ≫ l = j.hom ≫ A.map u' ≫ l' →
      F.map φ ≫ k = e.hom ≫ A.map φ' ≫ k' →
      F.map b ≫ k ≫ inv k' = l ≫ inv l' ≫ A.map b' →
      ∀ {E₀ : DerivedCategory (DifferentialStackModules (a.mixed q).X)} (i : E₀ ≅ E),
        MixedArrowComparison q a act hX hGX ht dW dE u' φ' b' hZ u (i.hom ≫ φ) b := by
  intro c F A j e Lc Kc l l' k k' hl hl' hk hk' hj he hu hφ hb E₀ i
  unfold MixedArrowComparison
  refine ⟨isDmSmallQcoh_of_retract hZ hE i.hom i.inv i.hom_inv_id, hK,
    p, hp, hP, O, j, F.mapIso i ≪≫ e, asIso l ≪≫ (asIso l').symm,
    asIso k ≪≫ (asIso k').symm, hj, dmTorsorObjectMarking_precomp c p hP hZ O e he i,
    ?_, ?_, ?_⟩
  · change F.map u ≫ l ≫ inv l' = j.hom ≫ A.map u'
    rw [← Category.assoc, hu, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · change F.map (i.hom ≫ φ) ≫ k ≫ inv k' = (F.map i.hom ≫ e.hom) ≫ A.map φ'
    rw [F.map_comp, Category.assoc, ← Category.assoc (F.map φ), hφ, Category.assoc,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.assoc]
  · change F.map b ≫ k ≫ inv k' = (l ≫ inv l') ≫ A.map b'
    rw [Category.assoc, hb]

end HodgeAtoms
