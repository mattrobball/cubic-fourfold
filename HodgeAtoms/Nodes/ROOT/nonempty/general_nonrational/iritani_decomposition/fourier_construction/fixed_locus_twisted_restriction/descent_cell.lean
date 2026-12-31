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

/-- Retain the action cell itself when identifying the restricted action with
the projection, so its further whiskerings can be computed. -/
theorem bigJFixed_descent_cell {X F TX TF : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (r r' : StackInGroupoids.Hom TF F)
    (b : Cell(TF,X;r.vcomp i,h.vcomp p)) (y : Cell(TF,X;r'.vcomp i,h.vcomp a))
    (K : D[X]) (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (hr : r' = r) :
    let z : Cell(TF,X;r.vcomp i,h.vcomp a) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := TF.toSchPseudofunctor)
        (G := X.toSchPseudofunctor)) _ _
        (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k i) hr.symm) ≪≫ y
    (fixedObstructionDescentIso i h p a r r' b y hX hF hTX hTF K δ ≪≫
        dmStackDerivedPullbackEqualityAppIso r' r hr hF hTF ((dmStackDerivedPullback i hX hF).obj K)).hom =
      (dmDerivedPullbackSquareOfTwoCell i r p h b hX hF hTX hTF).hom.app K ≫
        (dmStackDerivedPullback h hTX hTF).map δ.hom ≫
        (dmDerivedPullbackSquareOfTwoCell i r a h z hX hF hTX hTF).inv.app K := by
  subst r'
  dsimp only
  rw [eqToIso_refl, Iso.refl_trans]
  rw [dmStackDerivedPullbackEqualityAppIso_rfl, fixedObstructionDescentIso_def,
    Iso.trans_hom, Iso.refl_hom, Category.comp_id]
  rfl
end HodgeAtoms.Stack
