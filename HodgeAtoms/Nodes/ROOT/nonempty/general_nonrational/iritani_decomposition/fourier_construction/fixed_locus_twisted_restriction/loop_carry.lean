module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_slice
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "tot" => HodgeAtoms.markedCurveTotalMap

/-- Read a label weight on a second presentation over an identified base. -/
theorem bigJFixed_loop_carry {n : ℕ} {U : Scheme.{0}}
    {hG : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    (N : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
    (C : PointedPrestableFamily U n) (E : C.total ⟶ C.total) (r : Γ(U,⊤))
    (h : BigJFixedLoopWitness N C E r)
    (x : CoGrothendieck (markedCurveStack n)) (e : U = x.base)
    (a : x ⟶ x) (ha : a.base = 𝟙 _)
    (t : (familyOf x.fiber).space.left.obj ≅ yoneda.obj C.total)
    (hb : t.hom ≫ yoneda.map (C.toBase ≫ eqToHom e) = (familyOf x.fiber).space.hom.hom)
    (hm : ∀ j, ((familyOf x.fiber).marking j).hom ≫ t.hom =
      yoneda.map (eqToHom e.symm ≫ C.marking j))
    (ht : tot a ≫ t.hom = t.hom ≫ yoneda.map E) :
    ∀ s, N.carrier.val.map a.op s = gammaSmul' N ((eqToHom e.symm).appTop.hom r) s := by
  subst U
  obtain ⟨y,b,d,hc,hd,hs,he,hr⟩ := h
  have hb' : t.hom ≫ yoneda.map C.toBase = (familyOf x.fiber).space.hom.hom := by
    simpa using hb
  refine bigJFixed_loop_curve_scalar (x := x) (y := ⟨x.base,y⟩) (Iso.refl _) (t ≪≫ d.symm)
    ?_ ?_ a b ha hc ?_ N r hr
  · simp only [Iso.trans_hom,Iso.symm_hom,Iso.refl_hom,yoneda.map_id]
    erw [Category.comp_id,← hd,Category.assoc,d.inv_hom_id_assoc,hb']
  · intro j
    have h' : ((familyOf x.fiber).marking j).hom ≫ t.hom = yoneda.map (C.marking j) := by
      simpa using hm j
    simp only [Iso.trans_hom,Iso.symm_hom,Iso.refl_hom,yoneda.map_id]
    erw [Category.id_comp,← Category.assoc,h',← hs j,Category.assoc,d.hom_inv_id,Category.comp_id]
  · simp only [Iso.trans_hom,Iso.symm_hom]
    apply (cancel_mono d.hom).mp
    rw [Category.assoc,Category.assoc,d.inv_hom_id,Category.comp_id,ht,Category.assoc,
      he,Category.assoc,d.inv_hom_id_assoc]
end HodgeAtoms.Stack
