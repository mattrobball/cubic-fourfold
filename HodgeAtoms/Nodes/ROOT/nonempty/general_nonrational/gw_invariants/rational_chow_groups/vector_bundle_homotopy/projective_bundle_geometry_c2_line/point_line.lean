module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.section_incl
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_point_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.point_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_twist
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotientEqQuasicoherent

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Lines dual to twisted quotients: if the quotient `q` of `EFl^∨` is the quotient `q'` of `EF^∨`
twisted by `EL^∨`, then the line of `q` is the line of `q'` twisted by `EL`. -/
theorem exists_line_tensorIso_of_quotient_twist {T : Scheme.{u}} (EF EL EFl : FiniteLocallyFreeSheaf T)
    (ψ : EFl ≅ EF ⊗ EL) {O O' Λ Λ' : FiniteLocallyFreeSheaf T}
    (q : EFl.dual ⟶ O) (q' : EF.dual ⟶ O') (Φ : O ≅ O' ⊗ EL.dual)
    (h : q ≫ Φ.hom = ((FiniteLocallyFreeSheaf.dualFunctor.mapIso ψ.op).symm ≪≫
      finiteLocallyFree_dualTensorIso EF EL).hom ≫ q' ▷ EL.dual)
    (a : Λ ≅ O.dual) (a' : Λ' ≅ O'.dual) (i : Λ ⟶ EFl) (i' : Λ' ⟶ EF)
    (hi : i = a.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map (X := op O) (Y := op EFl.dual) q.op ≫
      (FiniteLocallyFreeSheaf.evalIso EFl).inv)
    (hi' : i' = a'.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map (X := op O') (Y := op EF.dual)
      q'.op ≫ (FiniteLocallyFreeSheaf.evalIso EF).inv) :
    ∃ k : Λ ≅ Λ' ⊗ EL, i ≫ ψ.hom = k.hom ≫ i' ▷ EL := by
  have gen : ∀ {A B D E : FiniteLocallyFreeSheaf T} (e : A ≅ B) (d : A ≅ D) (r : D ⟶ E)
      (q₀ : B ⟶ O) (Φ₀ : O ≅ E), q₀ ≫ Φ₀.hom = (e.symm ≪≫ d).hom ≫ r →
      (e.hom ≫ q₀) ≫ Φ₀.hom = d.hom ≫ r := fun e d r q₀ Φ₀ h₀ => by
    rw [Category.assoc, h₀, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  have swap : ∀ {A A' B B' : FiniteLocallyFreeSheaf T} (e : A ≅ A') (e' : B ≅ B') (f : A ⟶ B)
      (g : A' ⟶ B'), f ≫ e'.hom = e.hom ≫ g → e.inv ≫ f = g ≫ e'.inv := fun e e' f g h₀ => by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have fin : ∀ {A A' B C E D : FiniteLocallyFreeSheaf T} (a₀ : A ⟶ B) (m : B ⟶ C) (n : C ⟶ E)
      (ψ₀ : E ⟶ D ⊗ EL) (j₀ : B ⟶ O'.dual ⊗ EL) (b : A' ≅ O'.dual) (X : O'.dual ⟶ D),
      m ≫ n ≫ ψ₀ = j₀ ≫ X ▷ EL →
      (a₀ ≫ m ≫ n) ≫ ψ₀ = (a₀ ≫ j₀ ≫ b.inv ▷ EL) ≫ (b.hom ≫ X) ▷ EL :=
    fun a₀ m n ψ₀ j₀ b X h₀ => by
      rw [Category.assoc, Category.assoc, h₀, Category.assoc, Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id_assoc]
  let p : (EF ⊗ EL).dual ⟶ O :=
    (FiniteLocallyFreeSheaf.dualFunctor.mapIso ψ.op).hom ≫ q
  have hp : p ≫ Φ.hom = (finiteLocallyFree_dualTensorIso EF EL).hom ≫ q' ▷ EL.dual :=
    gen (FiniteLocallyFreeSheaf.dualFunctor.mapIso ψ.op) (finiteLocallyFree_dualTensorIso EF EL)
      (q' ▷ EL.dual) q Φ h
  obtain ⟨j, hj⟩ := exists_dual_line_twist EF EL O' O q' p Φ hp
  have h2 := swap (FiniteLocallyFreeSheaf.evalIso EFl) (FiniteLocallyFreeSheaf.evalIso (EF ⊗ EL))
    ψ.hom _ (FiniteLocallyFreeSheaf.evalIso_naturality ψ.hom)
  have hmap : FiniteLocallyFreeSheaf.dualFunctor.map (X := op O) (Y := op (EF ⊗ EL).dual) p.op =
      FiniteLocallyFreeSheaf.dualFunctor.map (X := op O) (Y := op EFl.dual) q.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (X := op EFl.dual) (Y := op (EF ⊗ EL).dual)
          (FiniteLocallyFreeSheaf.dualFunctor.map ψ.hom.op).op :=
    FiniteLocallyFreeSheaf.dualFunctor.map_comp (X := op O) (Y := op EFl.dual)
      (Z := op (EF ⊗ EL).dual) q.op (FiniteLocallyFreeSheaf.dualFunctor.map ψ.hom.op).op
  have hnat : FiniteLocallyFreeSheaf.dualFunctor.map (X := op O) (Y := op EFl.dual) q.op ≫
        (FiniteLocallyFreeSheaf.evalIso EFl).inv ≫ ψ.hom =
      FiniteLocallyFreeSheaf.dualFunctor.map (X := op O) (Y := op (EF ⊗ EL).dual) p.op ≫
        (FiniteLocallyFreeSheaf.evalIso (EF ⊗ EL)).inv :=
    (congrArg (fun z => FiniteLocallyFreeSheaf.dualFunctor.map (X := op O) (Y := op EFl.dual) q.op ≫
      z) h2).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (fun z => z ≫ (FiniteLocallyFreeSheaf.evalIso (EF ⊗ EL)).inv) hmap.symm))
  refine ⟨a ≪≫ j ≪≫ MonoidalCategory.whiskerRightIso a'.symm EL, ?_⟩
  rw [hi, hi']
  exact fin a.hom _ _ ψ.hom j.hom a' _ (hnat.trans hj)

/-- A twist isomorphism of the underlying sheaves of modules lifts to finite locally free sheaves,
compatibly with the quotient maps. -/
theorem exists_finiteLocallyFree_twist {T : Scheme.{u}} {A D N O O' : FiniteLocallyFreeSheaf T}
    (d : A ≅ D ⊗ N) (q : A ⟶ O) (q' : D ⟶ O') {Om O'm : T.Modules} (c : O.obj = Om)
    (c' : O'.obj = O'm) (r : A.obj ⟶ Om) (r' : D.obj ⟶ O'm) (hq : q.hom = r ≫ eqToHom c.symm)
    (hq' : q'.hom = r' ≫ eqToHom c'.symm) (Φ : Om ≅ O'm ⊗ N.obj)
    (h : r ≫ Φ.hom = ((Scheme.Modules.isFiniteLocallyFree T).ι.mapIso d ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι D N).symm).hom ≫
        (r' ⊗ₘ 𝟙 N.obj)) :
    ∃ Φf : O ≅ O' ⊗ N, q ≫ Φf.hom = d.hom ≫ q' ▷ N := by
  subst c
  subst c'
  rw [eqToHom_refl, Category.comp_id] at hq hq'
  subst hq
  subst hq'
  let ι := (Scheme.Modules.isFiniteLocallyFree T).ι
  refine ⟨ι.preimageIso (Φ ≪≫ Functor.Monoidal.μIso ι O' N), ?_⟩
  apply ι.map_injective
  rw [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Functor.map_comp]
  have e1 : ι.map q ≫ Φ.hom = (ι.map d.hom ≫ (Functor.Monoidal.μIso ι D N).inv) ≫
      ι.map q' ▷ ι.obj N := h.trans (congrArg (fun z =>
        (ι.map d.hom ≫ (Functor.Monoidal.μIso ι D N).inv) ≫ z) (MonoidalCategory.tensorHom_id _ _))
  rw [Iso.trans_hom, ← Category.assoc, e1, Category.assoc, Category.assoc,
    Functor.Monoidal.μIso_hom ι O' N, Functor.LaxMonoidal.μ_natural_left,
    ← Functor.Monoidal.μIso_hom ι D N, Iso.inv_hom_id_assoc]

/-- The tautological line of `EFl ≅ EF ⊗ EL` at a section of `P(EFl^∨)` is the tautological line of
`EF` at the image section twisted by `EL`, compatibly with the inclusions. -/
theorem schemeTensorTwistPointIso_lineTensor {T : Scheme.{u}} (EF EL EFl : FiniteLocallyFreeSheaf T)
    (hEL : ∀ t, EL.rank t = 1) (ψ : EFl ≅ EF ⊗ EL)
    (s : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent EFl).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent EFl).obj = 𝟙 T)
    (s' : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent EF).obj)
    (hss' : s ≫ (schemeTensorTwistPointIso EF EL EFl hEL ψ).hom = s')
    (hs' : s' ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent EF).obj = 𝟙 T)
    (i : (FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent EFl))) ⟶ EFl)
    (hi : i.hom = schemeTautologicalInclAtSection EFl s hs)
    (i' : (FiniteLocallyFreeSheaf.pullback s').obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent EF))) ⟶ EF)
    (hi' : i'.hom = schemeTautologicalInclAtSection EF s' hs') :
    ∃ k : (FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent EFl))) ≅
          (FiniteLocallyFreeSheaf.pullback s').obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent EF))) ⊗ EL,
      i ≫ ψ.hom = k.hom ≫ i' ▷ EL := by
  obtain ⟨q, a, hq, ha⟩ := schemeTautologicalInclAtSection_eq_dual EFl s hs
  obtain ⟨q', a', hq', ha'⟩ := schemeTautologicalInclAtSection_eq_dual EF s' hs'
  obtain ⟨Φ, hΦ⟩ := schemeTensorTwistPointIso_quotient EF EL EFl hEL ψ s hs s' hss' hs'
  rw [schemeDegreeOneQuotient_eq_quasicoherent] at hq hq'
  obtain ⟨Φf, hΦf⟩ := exists_finiteLocallyFree_twist
    ((FiniteLocallyFreeSheaf.dualFunctor.mapIso ψ.op).symm ≪≫ finiteLocallyFree_dualTensorIso EF EL)
    q q' (FiniteLocallyFreeSheaf.pullback_obj_obj s ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalO1 (dualQuasicoherent EFl))))
    (FiniteLocallyFreeSheaf.pullback_obj_obj s' ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalO1 (dualQuasicoherent EF)))) _ _ hq hq' Φ hΦ
  exact exists_line_tensorIso_of_quotient_twist EF EL EFl ψ q q' Φf hΦf a a' i i'
    (ObjectProperty.hom_ext _ (hi.trans ha)) (ObjectProperty.hom_ext _ (hi'.trans ha'))

end HodgeAtoms.Stack
