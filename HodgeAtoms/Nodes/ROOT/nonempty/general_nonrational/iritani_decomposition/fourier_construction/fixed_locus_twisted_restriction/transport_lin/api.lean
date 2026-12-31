module

public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.basic
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.basic

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false

/-- A commuting square of isomorphisms gives an equivariant identity
idempotent and determines the second vertical map by conjugation. -/
theorem bigJFixed_iso_square {C D : Type*} [Category* C] [Category* D]
    {M N : C} (P A : C ⥤ D) (e : M ≅ N)
    (a : P.obj M ≅ A.obj M) (b : P.obj N ≅ A.obj N)
    (h : P.map e.hom ≫ b.hom = a.hom ≫ A.map e.hom) :
    (P.map (e.hom ≫ e.inv) ≫ a.hom = a.hom ≫ A.map (e.hom ≫ e.inv)) ∧
      P.map e.inv ≫ a.hom ≫ A.map e.hom = b.hom := by
  constructor
  · rw [e.hom_inv_id, P.map_id, A.map_id, Category.id_comp, Category.comp_id]
  · rw [← h, ← Category.assoc, ← P.map_comp, e.inv_hom_id, P.map_id, Category.id_comp]

/-- Transport a linearization across an isomorphism with prescribed action square. -/
theorem bigJFixed_transport_lin {S : Scheme.{u}} {G : Over S} [GrpObj G]
    (Z : StackOver S) (hY : IsDeligneMumford Z.X)
    (act : DmStackGroupAction (S := S) (G := G) Z.X Z.toBase)
    (hP : IsDeligneMumford (groupSchemeActionProduct G Z).X)
    (hT : IsDeligneMumford (tripDom (S := S) (G := G) Z.toBase))
    {M N : DifferentialStackModules Z.X}
    (l : DmStackModuleLinearization S G hY act hP hT M)
    (e : M ≅ N) :
    let p : StackInGroupoids.Hom (groupSchemeActionProduct G Z).X Z.X :=
      groupSchemeActionProjectionPseudofunctor G Z
    let P := dmModulePullback p hY hP
    let A := dmModulePullback act.smul hY hP
    ∀ β : P.obj N ≅ A.obj N, P.map e.hom ≫ β.hom = l.lin.hom ≫ A.map e.hom →
      ∃ n : DmStackModuleLinearization S G hY act hP hT N, n.lin = β := by
  intro p P A β he
  have h := bigJFixed_iso_square P A e l.lin β he
  let n := dmStackModuleLinearization_retract S G hY act hP hT l e.inv e.hom e.inv_hom_id h.1
  exact ⟨n, Iso.ext h.2⟩

end HodgeAtoms
