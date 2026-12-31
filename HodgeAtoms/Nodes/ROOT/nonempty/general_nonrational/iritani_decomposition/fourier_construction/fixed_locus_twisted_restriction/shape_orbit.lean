module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_ranges
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_ranges
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_permute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.embedded_degree

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

open CategoryTheory.Limits IsLocalRing Opposite
/-- The ordered shapes of one pointed map form exactly one orbit. In
particular both the degree at the centre and those of all matched branches
are intrinsic to the original map. -/
theorem bigJFixed_shape_orbit (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left] {m s : ℕ}
    (G : MarkedMapObject Y.over.hom (𝟙 S) (m+1))
    (e : effectiveNumericalCurveClasses F.over.hom)
    (σ : Fin m → Fin s) (d : Fin s → effectiveNumericalCurveClasses Y.over.hom)
    (h : IsBigJFixedShape Y F i G ⟨s,e,σ,d⟩)
    (g : Σ t : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → Fin t) ×
      (Fin t → effectiveNumericalCurveClasses Y.over.hom)) :
    IsBigJFixedShape Y F i G g ↔
      ∃ π : Equiv.Perm (Fin s), g = ⟨s,e,π ∘ σ,d ∘ π.symm⟩ := by
  constructor
  swap
  · rintro ⟨π,rfl⟩
    exact bigJFixed_shape_permute Y F i G e σ d h π
  obtain ⟨t,e',τ,d'⟩ := g
  intro h'
  let C := G.of.obj.curve
  let f := G.of.obj.map ≫ pullback.fst Y.over.hom (𝟙 S)
  let W := connectedComponentIn (f ⁻¹' Set.range i.left)
      ((C.marking (Fin.last m)) (closedPoint ℂ))
  let x := fun l : Fin m => C.marking l.castSucc (closedPoint ℂ)
  have he : e = e' := by
    obtain ⟨A,a,hs,hd,_,_,ha,_,hr,_⟩ := (IsBigJFixedShape_iff Y F i G _).mp h
    obtain ⟨A',a',hs',hd',_,_,ha',_,hr',_⟩ := (IsBigJFixedShape_iff Y F i G _).mp h'
    exact bigJFixed_embedded_degree F i.left f A A' hs hs' hd hd' a a' (hr.trans hr'.symm) ha ha'
  subst e'
  obtain ⟨B,hW,hb,hd,hc,hm,ht⟩ := bigJFixed_shape_ranges Y F i G e σ d h
  obtain ⟨B',_,hb',hd',hc',hm',ht'⟩ := bigJFixed_shape_ranges Y F i G e τ d' h'
  obtain ⟨π,hπ,hτ⟩ := bigJFixed_match_ranges W hW x B σ B' τ hb hd hc hm
    (fun u => ⟨(ht u).1,(ht u).2.1,(ht u).2.2.imp (fun a => a.2.2) And.left⟩)
    hb' hd' hc' hm'
    (fun u => ⟨(ht' u).1,(ht' u).2.1,(ht' u).2.2.imp (fun a => a.2.2) And.left⟩)
  have hst : s = t := by simpa using Fintype.card_congr π
  subst t
  have hdeg (u) : d u = d' (π u) := by
    have hh := (ht u).2.2
    rw [hπ] at hh
    rcases hh with ⟨hs,hz,_⟩|⟨hi,_,P,b,hP,hβ,hbP,hr,hf⟩ <;>
      rcases (ht' (π u)).2.2 with ⟨hs',hz',_⟩|⟨hi',_,P',b',hP',hβ',hbP',hr',hf'⟩
    · exact hz.trans hz'.symm
    · exact (hi' hs.finite).elim
    · exact (hi hs'.finite).elim
    exact bigJFixed_embedded_degree Y (𝟙 Y.scheme) f P P' hP hP' hβ hβ' b b'
      (hr.trans hr'.symm) (by erw [Category.comp_id]; exact hf)
      (by erw [Category.comp_id]; exact hf')
  have heq : d' = d ∘ π.symm := by
    funext j
    simpa using (hdeg (π.symm j)).symm
  exact ⟨π, by rw [heq,hτ]⟩

end HodgeAtoms
