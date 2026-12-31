module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.semi_simplex_double
import HodgeAtoms.Nodes.«def».stack_layer.strictify_represented_diagram_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.vertex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels.source_augmentation_naturality_app

public noncomputable section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u



variable {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X)
  (a : SmoothAtlas X.toSchPseudofunctor)
local notation "Dg" => representedSmoothCech X hX a
local notation "IdX" => (𝟙 X.toSchPseudofunctor)
local notation "IdRep" => (stackIdentity_isRepresentable X)
local notation "Model" => relativeCechAlgebraicSpaceModels hX IdX IdRep a
local notation "Aug" => relativeCechSourceAugmentation hX IdX IdRep a
local notation "AugNat" => relativeCechEtaleAugmentationNaturality hX IdX IdRep a

set_option backward.isDefEq.respectTransparency false in
theorem repeatedVertex_augmentation
    {U B : SimplicialSpaceEtaleSite Dg} (r s : B ⟶ U)
    (T : Scheme.{u}ᵒᵖ) (x : B.obj.left.obj.obj T)
    (he : r.hom.left.hom.app T x = s.hom.left.hom.app T x)
    {I : Type} (q : Fin (B.obj.right.unop.len + 1) → I)
    (hq : q ∘ semiSimplexVertexMap r.hom.right.unop = q ∘ semiSimplexVertexMap s.hom.right.unop)
    (w : (relativeCechLevel.{u+1,u,u,u+1} I IdX a.map).obj ⟨T⟩)
    (d : ((relativeCechReindex.{u+1,u,u,u+1} q IdX a.map).app ⟨T⟩).toFunctor.obj w ≅
      (((Model B.obj.right).1.2.inv).app ⟨T⟩).toFunctor.obj ⟨⟨B.obj.hom.hom.app T x⟩⟩) :
    HEq (((AugNat r).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
      (((AugNat s).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) := by
  let E := (Model U.obj.right).1.2
  let y := (((Model B.obj.right).1.2.inv).app ⟨T⟩).toFunctor.obj ⟨⟨B.obj.hom.hom.app T x⟩⟩
  let R (v : B ⟶ U) :=
    ((relativeCechReindex.{u+1,u,u,u+1} (semiSimplexVertexMap v.hom.right.unop)
        IdX a.map).app ⟨T⟩).toFunctor.obj y
  let Z (u : U.obj.left.obj.obj T) :=
    (E.inv.app ⟨T⟩).toFunctor.obj ⟨⟨U.obj.hom.hom.app T u⟩⟩
  have factor (v : B ⟶ U) :
      ∃ p : R v ⟶ Z (v.hom.left.hom.app T x),
        ((AugNat v).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ = p.fst := by
    obtain ⟨k, hk⟩ := relativeCechEtaleAugmentationNaturality_app hX IdX IdRep a v ⟨T⟩ x
    refine ⟨((E.unit.hom.as.app ⟨T⟩).toNatTrans.app (R v)) ≫
      (E.inv.app ⟨T⟩).toFunctor.map k, hk.trans ?_⟩
    exact congrArg (· ≫ ((Aug U.obj.right).app ⟨T⟩).toFunctor.map k)
      (relativeCechSourceAugmentationNaturality_app hX IdX IdRep a v.hom.right T
        (B.obj.hom.hom.app T x)).2
  have comp (u v : U.obj.left.obj.obj T) (e : u = v) (p : R r ⟶ Z u) (b : R s ⟶ Z v) :
      HEq p.fst b.fst := by
    subst v
    exact heq_of_eq (repeatedVertex_fst a.map q _ _ hq E T w y (Z u) d p b)
  obtain ⟨p,hp⟩ := factor r
  obtain ⟨b,hb⟩ := factor s
  exact (heq_of_eq hp).trans ((comp _ _ he p b).trans (heq_of_eq hb.symm))

end HodgeAtoms.Stack
