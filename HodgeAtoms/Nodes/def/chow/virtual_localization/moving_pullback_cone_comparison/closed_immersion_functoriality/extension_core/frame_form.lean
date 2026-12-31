module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.linear_descent
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.ordinary_cover
public import Mathlib.RingTheory.Smooth.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Restrict a derivation to a ring whose ground scalars map to constants. -/
theorem coneSpecialization_restrictDerivation {k R A B C : Type}
    [CommRing k] [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k R] [Algebra A B] [Algebra A C] [Algebra B C]
    (r : R →+* B) (t : R →+* C) (ht : ∀ x, algebraMap B C (r x) = t x)
    (hc : ∀ x, ∃ y, r (algebraMap k R x) = algebraMap A B y)
    (D : Derivation A B C) :
    ∃ v : KaehlerDifferential k R →ₛₗ[t] C, ∀ x, v (KaehlerDifferential.D k R x) = D (r x) := by
  let : Algebra R C := t.toAlgebra
  let : Algebra k C := (t.comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hl (x y : R) : D (r (x * y)) = x • D (r y) + y • D (r x) := by
    rw [map_mul, D.leibniz, Algebra.smul_def, Algebra.smul_def, ht, ht]
    rfl
  let d : Derivation k R C := Derivation.mk'
    { toFun := fun x => D (r x)
      map_add' := by intros; simp
      map_smul' := by
        intro x y
        obtain ⟨a,ha⟩ := hc x
        rw [Algebra.smul_def, hl, ha, D.map_algebraMap, smul_zero, add_zero,
          IsScalarTower.algebraMap_smul, RingHom.id_apply] } hl
  exact ⟨{ toFun := d.liftKaehlerDifferential
           map_add' := map_add _
           map_smul' := fun x y => d.liftKaehlerDifferential.map_smul x y },
    fun x => d.liftKaehlerDifferential_comp_D x⟩

set_option backward.isDefEq.respectTransparency false in
/-- Ground scalars on the ambient scheme become scalars from the base of
the affine smooth chart, by the specified comparison over the base stack. -/
theorem coneSpecialization_chartScalars {k : Type} [CommRing k]
    {P Q V : Scheme.{0}} {S : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (schemeStack P) S)
    (h : StackInGroupoids.Hom S (schemeStack (Spec (.of k))))
    (b : P ⟶ Spec (.of k)) (hb : p.vcomp h = schemeStackMap b)
    (A : CommRingCat.{0}) (e : V ≅ Spec A) (r : Q ⟶ P) (s : Q ⟶ V)
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp p) ((schemeStackMap s).vcomp v)) :
    letI : Q.Over (Spec A) := ⟨s ≫ e.hom⟩
    ∀ x : k, ∃ y : A, r.appTop (b.appTop ((Scheme.ΓSpecIso (.of k)).inv x)) =
      ((Q.baseRingToStructurePresheaf A).app (op ⊤)) y := by
  let : Q.Over (Spec A) := ⟨s ≫ e.hom⟩
  obtain ⟨w, hw, _⟩ := schemeStackHom_representation (v.vcomp h)
  have he := hom_schemeStack_eq_of_iso
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hv h)
  change ((schemeStackMap r).vcomp p).vcomp h = ((schemeStackMap s).vcomp v).vcomp h at he
  rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc, hb, hw,
    ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq] at he
  obtain ⟨_,_,hu⟩ := schemeStackHom_representation (schemeStackMap (r ≫ b))
  have heq := (hu _ rfl).trans (hu _ he).symm
  intro x
  let z := (Scheme.ΓSpecIso (.of k)).inv x
  refine ⟨(Scheme.ΓSpecIso A).hom (e.inv.appTop (w.appTop z)), ?_⟩
  rw [Scheme.baseRingToStructurePresheaf_app_top]
  change (r ≫ b).appTop z = Scheme.Modules.baseRingToGlobalSections A Q _
  rw [heq, Scheme.Modules.baseRingToGlobalSections_apply]
  change (s ≫ w).appTop z = (s ≫ e.hom).appTop
    (((Scheme.ΓSpecIso A).hom ≫ (Scheme.ΓSpecIso A).inv) (e.inv.appTop (w.appTop z)))
  rw [Iso.hom_inv_id]
  change (s ≫ w).appTop z = ((s ≫ e.hom) ≫ e.inv).appTop (w.appTop z)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

set_option quotPrecheck false in
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Every scalar form on the chart differential has an ambient lift on
the finitely many chosen equations, by descent from ordinary charts. -/
theorem coneSpecialization_frameForm {k : Type} [CommRing k]
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (M : c.U.Modules) [M.IsQuasicoherent] (d : c.i.conormal.obj ⟶ M)
    (hd : IsChartCotangentDifferential hS a c M d)
    (h : StackInGroupoids.Hom S (schemeStack (Spec (.of k))))
    (b : c.P ⟶ Spec (.of k)) (hb : c.toTarget.vcomp h = schemeStackMap b)
    [Algebra k Γ(c.P, ⊤)] [Algebra.Smooth k Γ(c.P, ⊤)]
    (ha : ∀ x, algebraMap k Γ(c.P, ⊤) x = b.appTop ((Scheme.ΓSpecIso (.of k)).inv x))
    {n : ℕ} (γ : Fin n → IT c.i) (t : Γ(M, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(c.U, ⊤)) :
    ∃ v : KaehlerDifferential k Γ(c.P, ⊤) →ₛₗ[c.i.appTop.hom] Γ(c.U, ⊤), ∀ j,
      v (KaehlerDifferential.D k Γ(c.P, ⊤) (γ j).val) =
        t (Scheme.Modules.Hom.app d ⊤ (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
          (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk (γ j).val
            ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge (γ j).property))))) := by
  let t' : Γ(M, ⊤) →ₛₗ[(𝟙 c.U : c.U ⟶ c.U).appTop.hom] Γ(c.U, ⊤) :=
    { toFun := t
      map_add' := map_add _
      map_smul' := fun a x => t.map_smul a x }
  obtain ⟨R,hR,H⟩ := regularSpecialization_ordinaryCover hS a c M d hd (𝟙 c.U) t'
  refine coneSpecialization_projectiveDescent c.i.appTop.hom
    (fun j => KaehlerDifferential.D k Γ(c.P, ⊤) (γ j).val) _ R hR ?_
  intro U f hf hu
  obtain ⟨A,V,e,Q,_,r,_,s,_,v,⟨hv⟩,z,hz,D,hD⟩ := H f hf hu
  let : Q.Over (Spec A) := ⟨s ≫ e.hom⟩
  let : Algebra A Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom.toAlgebra
  let := z.appTop.hom.toAlgebra
  let : Algebra A Γ(U, ⊤) := (z.appTop.hom.comp ((Q.baseRingToStructurePresheaf A).app (op ⊤)).hom).toAlgebra
  obtain ⟨l,hl⟩ := coneSpecialization_restrictDerivation (k := k) (A := A) r.appTop.hom
    (f.appTop.hom.comp c.i.appTop.hom) (fun x => by
      change (z ≫ r).appTop x = (f ≫ c.i).appTop x
      rw [hz, Category.id_comp]) (fun x => by
        rw [ha]
        exact coneSpecialization_chartScalars c.toTarget h b hb A e r s v hv x) D
  exact ⟨l,fun j => (hl _).trans (hD (γ j))⟩

end HodgeAtoms.Stack
