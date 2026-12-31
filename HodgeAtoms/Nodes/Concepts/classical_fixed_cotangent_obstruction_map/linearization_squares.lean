module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.square_two_ways
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Two compatible cotangent squares carry the comparison between their top
edges to the corresponding comparison between their bottom edges. -/
theorem cotangent_linearization_of_squares
    {F X TF TX TB TB' : StackInGroupoids.{u}}
    {S : Scheme.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hTF : IsDeligneMumford TF) (hTX : IsDeligneMumford TX)
    (hB : IsAlgebraicStack (schemeStack S)) (hTB : IsAlgebraicStack TB) (hTB' : IsAlgebraicStack TB')
    {i : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : TF.toSchPseudofunctor ⟶ TX.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor} {pF : F.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {pTX : TX.toSchPseudofunctor ⟶ TB.toSchPseudofunctor} {pTF : TF.toSchPseudofunctor ⟶ TB'.toSchPseudofunctor}
    {p a : TX.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {p' a' : TF.toSchPseudofunctor ⟶ F.toSchPseudofunctor}
    {b d : TB.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {b' d' : TB'.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {c : TB'.toSchPseudofunctor ⟶ TB.toSchPseudofunctor}
    (ci : i ≫ pX ≅ pF ≫ 𝟙 _)
    (cp : p ≫ pX ≅ pTX ≫ b) (cp' : p' ≫ pF ≅ pTF ≫ b')
    (ca : a ≫ pX ≅ pTX ≫ d) (ca' : a' ≫ pF ≅ pTF ≫ d')
    (ch : h ≫ pTX ≅ pTF ≫ c)
    (before : p' ≫ i ≅ h ≫ p) (after : a' ≫ i ≅ h ≫ a)
    (bp : b' ≫ 𝟙 (schemeStack S).toSchPseudofunctor ≅ c ≫ b)
    (ba : d' ≫ 𝟙 (schemeStack S).toSchPseudofunctor ≅ c ≫ d)
    (A : RelativeDmCotangentPresentation pX) (C : RelativeDmCotangentPresentation pF)
    (B : RelativeDmCotangentPresentation pTX) (D : RelativeDmCotangentPresentation pTF)
    (e : (dmStackDerivedPullback p hX hTX).obj (A.cotangentObject hX hB) ≅
      (dmStackDerivedPullback a hX hTX).obj (A.cotangentObject hX hB))
    (e' : (dmStackDerivedPullback p' hF hTF).obj (C.cotangentObject hF hB) ≅
      (dmStackDerivedPullback a' hF hTF).obj (C.cotangentObject hF hB))
    (tx : e.hom ≫ (RelativeDmCotangentDescent hX hTX hB hTB pX pTX a d ca A B).val =
      (RelativeDmCotangentDescent hX hTX hB hTB pX pTX p b cp A B).val)
    (tf : e'.hom ≫ (RelativeDmCotangentDescent hF hTF hB hTB' pF pTF a' d' ca' C D).val =
      (RelativeDmCotangentDescent hF hTF hB hTB' pF pTF p' b' cp' C D).val)
    (hi : IsIso (RelativeDmCotangentDescent hF hTF hB hTB' pF pTF a' d' ca' C D).val) :
    let δ := (RelativeDmCotangentDescent hX hF hB hB pX pF i (𝟙 _) ci A C).val
    (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF
      (A.cotangentObject hX hB) e).hom ≫ (dmStackDerivedPullback a' hF hTF).map δ =
    (dmStackDerivedPullback p' hF hTF).map δ ≫ e'.hom := by
  have hp := relativeDmCotangentDescent_square_two_ways hF hX hTF hTX hB hTB hTB'
    ci cp cp' ch before bp (Iso.ext (schemeStack_twoCell_eq (T := S) _ _ _ _ _)) A C B D
  have ha := relativeDmCotangentDescent_square_two_ways hF hX hTF hTX hB hTB hTB'
    ci ca ca' ch after ba (Iso.ext (schemeStack_twoCell_eq (T := S) _ _ _ _ _)) A C B D
  intro δ
  apply (cancel_mono (RelativeDmCotangentDescent hF hTF hB hTB' pF pTF a' d' ca' C D).val).mp
  rw [Category.assoc, Category.assoc, tf, hp, ha, fixedObstructionDescentIso_def]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc ((dmStackDerivedPullback h hTX hTF).map _), ← Functor.map_comp, tx]

end HodgeAtoms
