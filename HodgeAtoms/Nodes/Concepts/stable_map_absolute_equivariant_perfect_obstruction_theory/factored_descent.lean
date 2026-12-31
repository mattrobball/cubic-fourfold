module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.equivariant_pull
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.differential_action
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

attribute [local instance high] smallEtaleHasDerivedCategory
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] instCategoryDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Pt" S:max => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {U Y C : StackOver S}
    {F : StackInGroupoids.Hom U.X Y.X} {ρ : StackInGroupoids.Hom U.X C.X}
    {a : DmStackGroupAction (G := G) U.X U.toBase}
    {b : DmStackGroupAction (G := G) Y.X Y.toBase}
    {c : DmStackGroupAction (G := G) C.X C.toBase}
    {s t : DmStackGroupAction (G := G) (Pt S).X (Pt S).toBase}
    (m : EquivariantDmStackMorphism U.X Y.X U.toBase Y.toBase F a b)
    (r : EquivariantDmStackMorphism U.X C.X U.toBase C.toBase ρ a c)
    (p : EquivariantDmStackMorphism Y.X (Pt S).X Y.toBase (Pt S).toBase Y.toBase b s)
    (q : EquivariantDmStackMorphism C.X (Pt S).X C.toBase (Pt S).toBase C.toBase c t)

/-- Both paths to the product with the base preserve the group coordinate and the structure map. -/
theorem equivariantProductToBaseCell :
    m.onProduct.vcomp p.onProduct = r.onProduct.vcomp q.onProduct := by
  apply equivariantLinearization_hbq_action_product_hom_ext
  · rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc, p.onProduct_fst,
      q.onProduct_fst, m.onProduct_fst, r.onProduct_fst]
  · rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc, p.onProduct_snd, q.onProduct_snd,
      ← strongTrans_vcomp_assoc, m.onProduct_snd, strongTrans_vcomp_assoc, m.overBase,
      ← strongTrans_vcomp_assoc r.onProduct, r.onProduct_snd, strongTrans_vcomp_assoc, r.overBase]

include m q in
/-- A morphism factored through the pullback of the target cotangent map
admits a source descent compatible with the linearization of the curve cotangent object. -/
theorem factoredDifferentialDescent
    (hst : t.smul = s.smul)
    (hU : IsDeligneMumford U.X) (hY : IsDeligneMumford Y.X)
    (hC : IsAlgebraicStack C.X) (hS : IsAlgebraicStack (schemeStack S))
    (hGU : IsDeligneMumford (groupSchemeActionProduct G U).X)
    (hGY : IsDeligneMumford (groupSchemeActionProduct G Y).X)
    (hGC : IsAlgebraicStack (groupSchemeActionProduct G C).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct G (Pt S)).X)
    (hZ : IsDeligneMumford (tripDom (G := G) U.toBase))
    (hW : IsDeligneMumford (tripDom (G := G) Y.toBase))
    (hf : Flat G.hom)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := U.X.toSchPseudofunctor)
      (G := (schemeStack S).toSchPseudofunctor)) (F.vcomp Y.toBase) (ρ.vcomp C.toBase))
    (P : RelativeDmCotangentPresentation Y.toBase) (R : RelativeDmCotangentPresentation ρ)
    (P' : RelativeDmCotangentPresentation p.onProduct)
    (R' : RelativeDmCotangentPresentation r.onProduct)
    {A : DerivedCategory.{1} (DifferentialStackModules U.X)}
    (j : A ≅ (dmStackDerivedPullback F hY hU).obj (P.cotangentObject hY hS))
    (d : A ⟶ R.cotangentObject hU hC)
    (hj : j.hom ≫ (RelativeDmCotangentDescent hY hU hS hC Y.toBase ρ F C.toBase e P R).val = d) :
    ∃ D : EquivariantActionGroupoidDescent S G hU a A hGU
      (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _),
      IsEquivariantDerivedHom hU a D
        (dmCotangentActionDescent (X := U) (Y := C) r hU hC hGU hGC R R' hf hZ) d := by
  let dy := dmCotangentActionDescent (X := Y) (Y := Pt S) p hY hS hGY hGS P P' hf hW
  obtain ⟨E, he⟩ := equivariantMorphism_pullbackDescent (C := U) (M := Y) m hU hY hGU hGY hZ hW _ dy
  obtain ⟨D, hd⟩ := exists_transportedDescent hU a E j
  refine ⟨D, ?_⟩
  unfold dy at he
  rw [dmCotangentActionDescent_descentIso] at he
  rw [isEquivariantDerivedHom_iff, dmCotangentActionDescent_descentIso, hd, he]
  symm
  have hw := q.smul_hom
  rw [hst] at hw
  have hi := (dmCotangentActionSquareIsos (X := U) (Y := C) r hU hC hGU hGC R R' hf).2
  exact factoredDifferential_linearization hY hS hU hC Y.toBase ρ C.toBase F e P R j d hj
    hGY hGS hGU hGC p.onProduct r.onProduct m.onProduct q.onProduct
    (eqc (equivariantProductToBaseCell (U := U) (Y := Y) (C := C) m r p q))
    (pr[G,Y]) b.smul (pr[G,Pt S]) s.smul (pr[G,U]) a.smul (pr[G,C]) c.smul
    (eqc p.onProduct_snd.symm) (eqc q.onProduct_snd.symm) (eqc p.smul_hom) (eqc hw)
    (eqc m.onProduct_snd.symm) (eqc r.onProduct_snd.symm) (eqc m.smul_hom) (eqc r.smul_hom)
    P' R' (dmCotangentTorusLinearization (X := Y) (Y := Pt S) p hY hS hGY hGS P P' hf)
    (dmCotangentTorusLinearization (X := U) (Y := C) r hU hC hGU hGC R R' hf)
    (dmCotangentTorusLinearization_hom_comp (X := Y) (Y := Pt S) p hY hS hGY hGS P P' hf)
    (dmCotangentTorusLinearization_hom_comp (X := U) (Y := C) r hU hC hGU hGC R R' hf)

end HodgeAtoms
