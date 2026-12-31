module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_eqvgen

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A representative of the zero rational section vanishes on some dense open subset of its
domain. -/
@[blueprint "rational_section_zero_germ_open_vanish"]
theorem rationalSection_mk_eq_zero_gives_dense_open_vanish
    {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (r : rationalSectionRepresentative X M)
    (h : (rationalSection.mk r : rationalSection X M) = zeroRationalSection X M) :
    ∃ B : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s},
      ∃ hB : B.1 ⊆ r.1.1,
        ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (hV : ∀ (T : Scheme.{u})
            (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
            dmFiniteTypeProperStacks.pointOfScheme X T
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ B.1),
          (r.2.1 (Opposite.op ⟨V, fun T g t => hB (hV T g t)⟩) :
            M.val.presheaf.obj (Opposite.op V)) =
            (0 : M.val.presheaf.obj (Opposite.op V)) := by
  have hrel : rationalSectionGermRelation X M r
      ⟨⟨Set.univ, @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology X),
        @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology X)⟩,
        ⟨fun V => (0 : M.val.presheaf.obj (Opposite.op V.unop.1)),
          fun _ => map_zero (M.val.presheaf.map _).hom⟩⟩ :=
    rationalSectionGerm_eqvgen X M _ _ (rationalSection.mk_eq_mk.mp h)
  rcases hrel with ⟨B, hBA, hagree⟩
  exact ⟨B, fun x hx => (hBA hx).1, fun V hV => hagree (Opposite.op ⟨V, hV⟩)⟩

end HodgeAtoms.Stack
