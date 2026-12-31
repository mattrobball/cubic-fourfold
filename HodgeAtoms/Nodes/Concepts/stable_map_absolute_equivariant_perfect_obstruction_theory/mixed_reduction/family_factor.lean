module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.descent_morphism_across_marked_overlap
public import HodgeAtoms.Nodes.Concepts.dm_kernel_pair_arrow_equation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.cotangent_factor
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.roof.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] instCategoryDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Common Cartesian cotangent comparisons and two marked source isomorphisms
give the arrow between the stage presentations for every isomorphic resolution. -/
theorem mixedArrowComparisonOfCotangentFamily {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))))
    (pair : EdidinGrahamStablePair (K := ℂ) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (hX : IsDeligneMumford X.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (ht : IsDeligneMumford (tripDom (G := G) X.toBase))

    {B U : Scheme.{0}} {H C D R : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford (pair.mixed q).X)
    (p : StackInGroupoids.Hom (pair.principalCover q).X X.X)
    (hp : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p)
    (hP : IsDeligneMumford (pair.principalCover q).X)
    (O : DmTorsorActionOverlap (pair.principalProjection q).left p act) :
    let Z := (pair.mixed q).X
    let P := (pair.principalCover q).X
    let τ : St P ⟶ St Z := (pair.principalProjection q).left
    let x := X.toBase
    ∀ (hB : IsAlgebraicStack (schemeStack B)) (hS : IsAlgebraicStack (schemeStack S))
    (hU : IsAlgebraicStack (schemeStack U))
    (hH : IsAlgebraicStack H) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (hR : IsAlgebraicStack R)
    (z : St Z ⟶ St (schemeStack B))
    (u : St P ⟶ St (schemeStack U))
    (f : St Z ⟶ St H) (e : StackInGroupoids.Hom H (schemeStack B))
    (he : e.IsFiberwiseEquiv)
    (g : St Z ⟶ St C) (a : St C ⟶ St (schemeStack B))
    (l : St X.X ⟶ St D) (b : St D ⟶ St (schemeStack S))
    (w : St P ⟶ St R) (d : St R ⟶ St (schemeStack U))
    (af : 𝟙 (St Z) ≫ z ≅ f ≫ e) (ag : 𝟙 (St Z) ≫ z ≅ g ≫ a)
    (al : 𝟙 (St X.X) ≫ x ≅ l ≫ b) (aw : 𝟙 (St P) ≫ u ≅ w ≫ d)
    (i : St R ⟶ St C) (j : St R ⟶ St D) (k : St (schemeStack U) ⟶ St H)
    (s : St (schemeStack U) ⟶ St (schemeStack B))
    (t : St (schemeStack U) ⟶ St (schemeStack S))
    (ei : i ≫ a ≅ d ≫ s) (ej : j ≫ b ≅ d ≫ t) (ek : k ≫ e ≅ s)
    (ef : τ ≫ f ≅ u ≫ k) (eg : τ ≫ g ≅ w ≫ i) (el : p ≫ l ≅ w ≫ j)
    (ez : τ ≫ z ≅ u ≫ s) (ex : p ≫ x ≅ u ≫ t)
    (A : RelativeDmCotangentPresentation z) (L : RelativeDmCotangentPresentation x)
    (Q : RelativeDmCotangentPresentation u) (F : RelativeDmCotangentPresentation f)
    (G₀ : RelativeDmCotangentPresentation g) (I : RelativeDmCotangentPresentation l)
    (W : RelativeDmCotangentPresentation w),
    let c := (RelativeDmCotangentDescent hZ hZ hB hH z f (𝟙 _) e af A F).val
    let m := (RelativeDmCotangentDescent hZ hZ hB hC z g (𝟙 _) a ag A G₀).val
    let n := (dmDerivedPullbackIdentityIso X.X hX).inv.app (L.cotangentObject hX hS) ≫
      (RelativeDmCotangentDescent hX hX hS hD x l (𝟙 _) b al L I).val
    let Zcot := (RelativeDmCotangentDescent hZ hP hH hU f u τ k ef F Q).val
    let Xcot := (RelativeDmCotangentDescent hX hP hS hU x u p t ex L Q).val
    let Zrel := (RelativeDmCotangentDescent hZ hP hC hR g w τ i eg G₀ W).val
    let Xrel := (RelativeDmCotangentDescent hX hP hD hR l w p j el I W).val

    let J := dmStackDerivedPullback τ hZ hP
    let N := dmStackDerivedPullback p hX hP
    ∀ (_ : IsIso Zcot) (_ : IsIso Xcot) (_ : IsIso Zrel) (_ : IsIso Xrel)
      {W' E' : Der[X.X]} {V E : Der[Z]}
    (dW : EquivariantActionGroupoidDescent S G hX act W' hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    (dE : EquivariantActionGroupoidDescent S G hX act E' hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))

      (u' : W' ⟶ L.cotangentObject hX hS) (φ' : E' ⟶ I.cotangentObject hX hD)
      (u₀ : V ⟶ F.cotangentObject hZ hH) (φ : E ⟶ G₀.cotangentObject hZ hC)
      (_ : IsDmSmallQcoh hZ E) (_ : IsDmSmallQcoh hZ (G₀.cotangentObject hZ hC))
      (jW : J.obj V ≅ N.obj W') (jE : J.obj E ≅ N.obj E'),
      DmEquivariantTorsorObjectMarking τ p act O hX hP hZ hGX ht jW dW →
      DmEquivariantTorsorObjectMarking τ p act O hX hP hZ hGX ht jE dE →
      J.map u₀ ≫ Zcot = jW.hom ≫ N.map u' ≫ Xcot →
      J.map φ ≫ Zrel = jE.hom ≫ N.map φ' ≫ Xrel →
      ∃ b₀ : F.cotangentObject hZ hH ⟶ G₀.cotangentObject hZ hC, c ≫ b₀ = m ∧
        ∀ {E₀ : Der[Z]} (res : E₀ ≅ E),
          MixedArrowComparison q pair act hX hGX ht dW dE u' φ' n hZ u₀ (res.hom ≫ φ) b₀ := by
  intro Z P τ x hB hS hU hH hC hD hR z u f e he g a l b w d af ag al aw i j k s t ei ej ek
    ef eg el ez ex A L Q F G₀ I W c m n Zcot Xcot Zrel Xrel J N hz hx hr hi W' E' V E dW dE
    u' φ' u₀ φ hE hK jW jE hw hmark hu hφ
  obtain ⟨b₀, hb, comm⟩ := mixedChartCotangentFactor hZ hX hP hB hS hU hH hC hD hR z x u
    f e he g a l b w d af ag al aw τ p i j k s t ei ej ek ef eg el ez ex A L Q F G₀ I W hx hi
  exact ⟨b₀, hb, mixedArrowComparisonOfRoof q pair act hX hGX ht dW dE u' φ' n hZ u₀ φ b₀
    hE hK p hp hP O jW jE Zcot Xcot Zrel Xrel hz hx hr hi hw hmark hu hφ comm⟩

end HodgeAtoms
