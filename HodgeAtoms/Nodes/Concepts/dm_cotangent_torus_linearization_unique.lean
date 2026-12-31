module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
variable (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
variable (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X)
variable (A : RelativeDmCotangentPresentation f)

/-- There is exactly one projection-to-action isomorphism computed by all
presentations of the product morphism. A smooth target atlas supplies one such presentation. -/
@[blueprint "dm_cotangent_torus_linearization_unique"]
theorem dmCotangentTorusLinearizationUnique (hFlat : Flat G.hom) :
    ∃! α, ∀ P : RelativeDmCotangentPresentation m.onProduct,
      dmCotangentTorusLinearization (X := X) (Y := Y) m hX hY hGX hGY A P hFlat = α := by
  obtain ⟨a⟩ := hGY.nonempty_smoothAtlas
  let B := RelativeDmCotangentPresentation.ofSmoothAtlas (f := m.onProduct) hGX hGY a
  let lin (P : RelativeDmCotangentPresentation m.onProduct) :=
    dmCotangentTorusLinearization m hX hY hGX hGY A P hFlat
  let px := groupSchemeActionProjectionPseudofunctor G X
  let py := groupSchemeActionProjectionPseudofunctor G Y
  let p (P : RelativeDmCotangentPresentation m.onProduct) :=
    (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct px py
      (eqToIso m.onProduct_snd.symm) A P).val
  let d (P : RelativeDmCotangentPresentation m.onProduct) :=
    (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct actX.smul actY.smul
      (eqToIso m.smul_hom) A P).val
  have triangle (P : RelativeDmCotangentPresentation m.onProduct) :
      (lin P).hom ≫ d P = p P := by
    obtain ⟨hp, hd⟩ := dmCotangentActionSquareIsos m hX hY hGX hGY A P hFlat
    let : IsIso (p P) := hp
    let : IsIso (d P) := hd
    change (p P ≫ inv (d P)) ≫ d P = p P
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨lin B, ?_, fun _ hα => (hα B).symm⟩
  intro C
  symm
  apply Iso.ext
  let : IsIso (d C) := (dmCotangentActionSquareIsos m hX hY hGX hGY A C hFlat).2
  apply (cancel_mono (d C)).mp
  let changePresentation := (dmCotangentIdentitySquareIso hGX hGY m.onProduct B C).hom
  have hp : p B ≫ changePresentation = p C :=
    dmCotangentComparisonChangeTarget hX hGX hY hGY px py (eqToIso m.onProduct_snd.symm) A B C
  have hd : d B ≫ changePresentation = d C :=
    dmCotangentComparisonChangeTarget hX hGX hY hGY actX.smul actY.smul
      (eqToIso m.smul_hom) A B C
  change (lin B).hom ≫ d C = (lin C).hom ≫ d C
  rw [triangle C, ← hp, ← hd, ← Category.assoc, triangle B]

end HodgeAtoms
