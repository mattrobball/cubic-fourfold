module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.dm_kernel_pair_arrow_equation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_hom_descent
import StacksFrontier.CategoryTheory.Abelian.ExactOnHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Derived pullback preserves addition, hence also binary biproducts. -/
theorem dmStackDerivedPullback_additive {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X) :
    (dmStackDerivedPullback g hY hX).Additive :=
  Stacks.CategoryTheory.ExactOnHom.additive_of_adjunction
    (Sheaf.derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism g hY hX)).derivedAdj

variable {k : Type u} [Field k] {r : ℕ} {i d : ℤ}
  {Q : StackOver (Spec (CommRingCat.of k))}
  (a : EdidinGrahamStablePair (K := k) r i d)
  (q : StackOver.Hom Q (quotientStackOver
    (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))))

/-- An isomorphism satisfying the kernel-pair equation on the good-pair torsor
descends to an isomorphism with the given pullback. -/
theorem goodPairPrincipalProjection_descendIso
    (hP : IsDeligneMumford (a.principalCover q).X) (hZ : IsDeligneMumford (a.mixed q).X)
    (E K : DerivedCategory (DifferentialStackModules (a.mixed q).X))
    (hE : IsDmSmallQcoh hZ E) (hK : IsDmSmallQcoh hZ K) :
    let t := (a.principalProjection q).left
    let L := dmStackDerivedPullback t hZ hP
    ∀ j : L.obj E ≅ L.obj K, DmKernelPairArrowEquation t hP hZ j.hom →
      ∃ e : E ≅ K, L.map e.hom = j.hom := by
  intro t L j hj
  let G := (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))).X
  obtain ⟨_, _, _, e, _, p, cart⟩ := goodPairPrincipalCoverClassified G a.pair.quotient
    q a.pair.torsorObject a.classifying a.classifies
  let z : StackOver.Hom (a.mixed q) (quotientStackOver G
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))) :=
    @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of k)))) _ _ _ _
      (StackOver.twoFibreProductFst q a.classifying) q
  have desc := fun (A B : DerivedCategory (DifferentialStackModules (a.mixed q).X))
      (hB : IsDmSmallQcoh hZ B) =>
    torusTorsorDerivedHomDescent r (a.principalProjection q) hP hZ A B hB z e p cart
  have hi : DmKernelPairArrowEquation t hP hZ j.inv := by
    unfold DmKernelPairArrowEquation at hj ⊢
    dsimp only at hj ⊢
    have invert (F G : DerivedCategory (DifferentialStackModules (a.principalCover q).X) ⥤
          DerivedCategory (DifferentialStackModules (twoFibreProductStack t t)))
        {X Y : DerivedCategory (DifferentialStackModules (a.principalCover q).X)} (i : X ≅ Y) (x : F.obj X ⟶ G.obj X) (y : F.obj Y ⟶ G.obj Y)
        (h : F.map i.hom ≫ y = x ≫ G.map i.hom) :
        F.map i.inv ≫ x = y ≫ G.map i.inv := by
      apply (cancel_epi (F.map i.hom)).mp
      rw [← Category.assoc, ← F.map_comp, i.hom_inv_id, F.map_id, Category.id_comp,
        ← Category.assoc, h, Category.assoc, ← G.map_comp, i.hom_inv_id, G.map_id, Category.comp_id]
    exact invert _ _ j _ _ hj
  obtain ⟨f, hf⟩ := ((desc E K hK).2 j.hom).mpr hj
  obtain ⟨g, hg⟩ := ((desc K E hE).2 j.inv).mpr hi
  change L.map f = j.hom at hf
  change L.map g = j.inv at hg
  have hfg : f ≫ g = 𝟙 E := by
    apply (desc E E hE).1
    change L.map (f ≫ g) = L.map (𝟙 E)
    rw [L.map_comp, hf, hg, j.hom_inv_id, L.map_id]
  have hgf : g ≫ f = 𝟙 K := by
    apply (desc K K hK).1
    change L.map (g ≫ f) = L.map (𝟙 K)
    rw [L.map_comp, hf, hg, j.inv_hom_id, L.map_id]
  exact ⟨⟨f, g, hfg, hgf⟩, hf⟩

end HodgeAtoms
