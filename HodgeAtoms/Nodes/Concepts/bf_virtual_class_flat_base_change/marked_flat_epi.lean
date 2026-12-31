module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Oka.Algebra.Category.ModuleCat.Sheaf.LocallySurjective

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
theorem epi_of_markedFlatSections {X : StackInGroupoids.{0}}
    {D : Type 1} [Category.{1} D] (K : GrothendieckTopology D)
    (b : X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    [b.IsDenseSubsite ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) K]
    {R : Sheaf K RingCat.{1}} {A B : SheafOfModules.{1} R} (f : A ⟶ B) [Epi f]
    {N M : StackFiniteLocallyFreeModule X} (q : N.carrier ⟶ M.carrier)
    (c : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ b.op ⋙ A.val.presheaf)
    (d : M.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ b.op ⋙ B.val.presheaf)
    (hc : ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (m : N.carrier.val.obj (op x)),
        f.val.app (op (b.obj x)) (c.hom.app (op x) (ULift.up m)) =
          d.hom.app (op x) (ULift.up (q.val.app (op x) m))) : Epi q := by
  let J := (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  have hf := SheafOfModules.isLocallySurjective_toSheaf_map_of_epi f
  apply (SheafOfModules.toSheaf _).epi_of_epi_map
  suffices Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf _).map q) from
    Sheaf.epi_of_isLocallySurjective _
  constructor
  intro x y
  let z := d.hom.app (op x) (ULift.up y)
  have hs := Presheaf.imageSieve_mem K ((SheafOfModules.toSheaf R).map f).hom
    (U := op (b.obj x)) z
  refine J.superset_covering ?_ (Functor.IsCocontinuous.cover_lift (G := b) (K := K) hs)
  intro w g hg
  obtain ⟨t, ht⟩ := hg
  obtain ⟨⟨m⟩, rfl⟩ := (ConcreteCategory.bijective_of_isIso (c.hom.app (op w))).2 t
  refine ⟨m, ?_⟩
  have he : d.hom.app (op w) (ULift.up (q.val.app (op w) m)) =
      d.hom.app (op w) (ULift.up (M.carrier.val.map g.op y)) :=
    (hc w m).symm.trans (ht.trans (NatTrans.naturality_apply d.hom g.op (ULift.up y)).symm)
  exact congrArg ULift.down ((ConcreteCategory.bijective_of_isIso (d.hom.app (op w))).1 he)

end HodgeAtoms.Stack
