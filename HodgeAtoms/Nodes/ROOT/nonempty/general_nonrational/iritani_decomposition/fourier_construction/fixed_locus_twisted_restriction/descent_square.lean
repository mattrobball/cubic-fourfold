module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_transport
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Transport a restricted descent isomorphism to the common projection when
the action map agrees with that projection. -/
theorem bigJFixed_descent_square {X F TX TF : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (r r' : StackInGroupoids.Hom TF F)
    (b : Cell(TF,X;r.vcomp i,h.vcomp p)) (y : Cell(TF,X;r'.vcomp i,h.vcomp a))
    (K : D[X]) (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (hr : r' = r) :
    ∃ z : Cell(TF,X;r.vcomp i,h.vcomp a),
      (fixedObstructionDescentIso i h p a r r' b y hX hF hTX hTF K δ ≪≫
        dmStackDerivedPullbackEqualityAppIso r' r hr hF hTF ((dmStackDerivedPullback i hX hF).obj K)).hom =
      (dmDerivedPullbackSquareOfTwoCell i r p h b hX hF hTX hTF).hom.app K ≫
        (dmStackDerivedPullback h hTX hTF).map δ.hom ≫
        (dmDerivedPullbackSquareOfTwoCell i r a h z hX hF hTX hTF).inv.app K := by
  subst r'
  refine ⟨y, ?_⟩
  rw [dmStackDerivedPullbackEqualityAppIso_rfl, fixedObstructionDescentIso_def,
    Iso.trans_hom, Iso.refl_hom, Category.comp_id]
  rfl
end HodgeAtoms.Stack
