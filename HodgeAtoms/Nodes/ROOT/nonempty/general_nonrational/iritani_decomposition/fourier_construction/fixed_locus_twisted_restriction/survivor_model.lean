module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.section_smul_laws
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "cm(" x ")" => CoGrothendieck.map x
set_option quotPrecheck false
local notation "fam(" f "," z ")" => familyOf (cm(f).obj z).fiber
variable {Q B : StackInGroupoids.{0}} {n m : ℕ}
    {hG : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} m)}
    {hS' : (markedCurveStack.{0} m).IsStack Scheme.fppfTopology}
    {L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩}
    {M : StackFiniteLocallyFreeModule ⟨markedCurveStack m,hG',hS'⟩}

/-- The identity loop acts trivially on the line at every marking. -/
theorem bigJFixed_survivor_refl (x : St[Q] ⟶ St[B]) (b : St[B] ⟶ markedCurveStack n)
    (i : Fin n) (E : StackFiniteLocallyFreeModule Q)
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L)
    (e : Nonempty (E.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Q) (x ≫ b) L).carrier)) :
    BigJFixedSurvivor x (Iso.refl _) b i E (fun _ _ => 1) := by
  refine (BigJFixedSurvivor_iff ..).mpr ⟨hG,hS,L,hL,e,fun R u => ?_⟩
  refine (BigJFixedLoopScalar_iff ..).mpr ?_
  intro ω v
  have hω : ω = 𝟙 _ := (CoGrothendieck.ι St[B] (Spec R)).map_id _
  erw [hω,CategoryTheory.Functor.map_id,op_id]
  exact (Stacks.PresheafOfModules.map_id_apply _ _ _).trans (gammaSmul'_one L v).symm

/-- Natural identifications of marked domains induce an isomorphism of their cotangent lines. -/
theorem bigJFixed_survivor_model (g : St[Q] ⟶ markedCurveStack n) (f : St[Q] ⟶ markedCurveStack m)
    {i : Fin n} {j : Fin m}
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L)
    (hM : IsPrestableMarkedCotangentRepresentation j hG' hS' M)
    (e : ∀ z : St[Q].CoGrothendieck, (fam(g,z)).space.left.obj ≅ (fam(f,z)).space.left.obj)
    (hb : ∀ z, (e z).hom ≫ (fam(f,z)).space.hom.hom = (fam(g,z)).space.hom.hom)
    (hm : ∀ z, ((fam(g,z)).marking i).hom ≫ (e z).hom = ((fam(f,z)).marking j).hom)
    (hn : ∀ {z w} (u : z ⟶ w), HodgeAtoms.markedCurveTotalMap (cm(g).map u) ≫ (e w).hom =
      (e z).hom ≫ HodgeAtoms.markedCurveTotalMap (cm(f).map u)) :
    Nonempty ((stackFiniteLocallyFree_pullback (Z := Q) f M).carrier ≅
      (stackFiniteLocallyFree_pullback (Z := Q) g L).carrier) := by
  let c : MarkedFamilyContraction (X := Q) i j g f :=
    { map := fun x => (e ⟨_,x⟩).hom
      «over» := fun x => hb ⟨_,x⟩
      mark := fun x => hm ⟨_,x⟩
      natural := fun _ _ u => (hn u).symm }
  have mono {A B : Scheme.{0}ᵒᵖ ⥤ Type} (s : A ≅ B) : Mono s.hom := by infer_instance
  exact bigJFixed_survivor_iso c (fun x => mono (e ⟨_,x⟩)) hL hM

end HodgeAtoms.Stack
