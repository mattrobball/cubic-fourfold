module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation.api
import HodgeAtoms.Nodes.Concepts.presentation_square_cochain_compat_double
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.cochain_presentation_compat_square_transport
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

private theorem transportResolutionTerm {C D : Type*} [Category* C] [Category* D]
    (P A : C ⥤ D) {U V W : C} (e : U ≅ W) (b : U = V) (c : V = W)
    (he : e.hom = (eqToIso b ≪≫ eqToIso c).hom)
    (l : P.obj U ≅ A.obj U) (m : P.obj V ≅ A.obj V)
    (hl : l.hom = P.map (eqToHom b) ≫ m.hom ≫ A.map (eqToHom b.symm)) :
    ∃ t : P.obj W ≅ A.obj W, HEq t m ∧ t.hom = P.map e.inv ≫ l.hom ≫ A.map e.hom := by
  subst W V
  have he' : e = Iso.refl _ := Iso.ext (by simpa using he)
  subst e
  exact ⟨m, HEq.rfl, by simp [hl]⟩

private theorem transportResolutionDifferential {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] (P A : C ⥤ D) {K L : CochainComplex C ℤ} (e : K ≅ L)
    (l : ∀ n, P.obj (K.X n) ≅ A.obj (K.X n))
    (m : ∀ n, P.obj (L.X n) ≅ A.obj (L.X n))
    (h : ∀ n, (m n).hom = P.map (e.inv.f n) ≫ (l n).hom ≫ A.map (e.hom.f n))
    (hd : ∀ n, P.map (K.d n (n+1)) ≫ (l (n+1)).hom = (l n).hom ≫ A.map (K.d n (n+1)))
    (n : ℤ) :
    P.map (L.d n (n+1)) ≫ (m (n+1)).hom = (m n).hom ≫ A.map (L.d n (n+1)) := by
  rw [h, h, ← Category.assoc, ← P.map_comp, ← e.inv.comm, P.map_comp,
    Category.assoc, ← Category.assoc (P.map (K.d n (n+1))), hd]
  simp only [Category.assoc, ← A.map_comp, e.hom.comm]

/-- The presentation square on the two nonzero terms supplies the cochain square on
the given resolution, with the original linearizations at both endpoints. -/
theorem exists_resolutionLinearization
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X B : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    {f : StackInGroupoids.Hom X B} {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory f hX hB)
    {act : DmStackGroupAction (G := G) X toBase}
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (L : EquivariantTwoTermLinearization S G hX act (DerivedCategory.Q.obj E.resolution)
      E.twoTermPresentation hP)
    (desc : EquivariantActionGroupoidDescent S G hX act (DerivedCategory.Q.obj E.resolution)
      hP (smallEtaleHasDerivedCategory _) L.hTriple (smallEtaleHasDerivedCategory _))
    (hs : EquivariantTwoTermLinearization.PresentationSquare S G hX L
      (smallEtaleHasDerivedCategory _) desc) :
    ∃ l : ∀ n, DmStackModuleLinearization S G hX act hP L.hTriple (E.resolution.X n),
      HEq (l (-1)).lin L.linNeg.lin ∧ HEq (l 0).lin L.linZero.lin ∧
      ∃ hd : ∀ n, (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hP).map (E.resolution.d n (n+1)) ≫ (l (n+1)).lin.hom =
        (l n).lin.hom ≫ (dmModulePullback act.smul hX hP).map (E.resolution.d n (n+1)),
        CochainPresentationCompatSquare hX act hP L.hTriple desc E.resolution l hd (Iso.refl _) := by
  let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hP
  let A := dmModulePullback act.smul hX hP
  let : P.Additive := by
    dsimp only [P]
    rw [dmModulePullback_def]
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism _ hX hP)).choose
  let := E.boundedBelow
  let := E.boundedAbove
  obtain ⟨θ, hθ, hm, hz⟩ := twoTermPresentation_iso E
  let l₀ := twoTermDoubleLinearization hX L
  have aux : ∀ {U V : DifferentialStackModules X} (e : U = V)
      (l : DmStackModuleLinearization S G hX act hP L.hTriple U)
      (t : P.obj V ≅ A.obj V), HEq t l.lin →
      ∃ m : DmStackModuleLinearization S G hX act hP L.hTriple V, m.lin = t := by
    rintro U V rfl l t h
    exact ⟨l, (eq_of_heq h).symm⟩
  have terms (n : ℤ) : ∃ t : DmStackModuleLinearization S G hX act hP L.hTriple (E.resolution.X n),
      (n = -1 → HEq t.lin L.linNeg.lin) ∧ (n = 0 → HEq t.lin L.linZero.lin) ∧
      t.lin.hom = P.map (θ.inv.f n) ≫ (l₀ n).lin.hom ≫ A.map (θ.hom.f n) := by
    by_cases hn : n = -1
    · subst n
      obtain ⟨t, ht, he⟩ := transportResolutionTerm P A (HomologicalComplex.Hom.isoApp θ (-1))
        (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk E.twoTermPresentation.differential))
        (twoTermPresentation_neg E) hm (l₀ (-1)).lin L.linNeg.lin
        (twoTermDoubleLinearization_lin_hom_neg_one hX L)
      obtain ⟨m, rfl⟩ := aux (twoTermPresentation_neg E) L.linNeg t ht
      exact ⟨m, fun _ => ht, fun h => (by omega : False).elim, he⟩
    by_cases h0 : n = 0
    · subst n
      obtain ⟨t, ht, he⟩ := transportResolutionTerm P A (HomologicalComplex.Hom.isoApp θ 0)
        (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk E.twoTermPresentation.differential))
        (twoTermPresentation_zero E) hz (l₀ 0).lin L.linZero.lin
        (twoTermDoubleLinearization_lin_hom_sub_one hX L)
      obtain ⟨m, rfl⟩ := aux (twoTermPresentation_zero E) L.linZero t ht
      exact ⟨m, fun h => (hn h).elim, fun _ => ht, he⟩
    have hz' : IsZero (E.resolution.X n) := by
      rcases lt_or_ge n (-1) with h|h
      · exact E.resolution.isZero_of_isStrictlyGE (-1) n h
      · exact E.resolution.isZero_of_isStrictlyLE 0 n (by omega)
    exact ⟨dmStackModuleLinearization_of_isZero hX hP L.hTriple hz',
      fun h => (hn h).elim, fun h => (h0 h).elim, (P.map_isZero hz').eq_of_src _ _⟩
  choose l hl using terms
  have he := fun n => (hl n).2.2
  have hd := transportResolutionDifferential P A θ (fun n => (l₀ n).lin)
    (fun n => (l n).lin) he (twoTermDoubleLinearization_diff_eq hX L)
  refine ⟨l, (hl (-1)).1 rfl, (hl 0).2.1 rfl, hd, ?_⟩
  exact (cochainPresentationCompatSquareTransport hX act hP L.hTriple desc θ l₀
    (twoTermDoubleLinearization_diff_eq hX L) l hd he E.twoTermPresentation.iso (Iso.refl _)
    (by rw [hθ, Iso.refl_hom, Category.comp_id]; rfl)).mp
      ((presentationSquare_iff_cochainPresentationCompatSquare_double hX L _ desc).mp hs)

end HodgeAtoms
