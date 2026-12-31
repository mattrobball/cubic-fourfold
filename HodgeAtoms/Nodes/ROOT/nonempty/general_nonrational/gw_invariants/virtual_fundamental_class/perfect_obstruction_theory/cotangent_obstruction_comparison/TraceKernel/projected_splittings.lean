module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.presentation_splitting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pullback_over_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.direct_restrict_natural
public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

open Stacks.AlgebraicGeometry (RingedSite RingedToposHom)
open Stacks.Deformation.ToposThickening.RingedToposExtensionProblem
open Stacks.Sheaves.ToposPushforward (inverseImageCommRingFunctor)
universe u v w z

open Stacks.Deformation

open Stacks.Sites.FreeAlgebra Stacks.Sites.Conormal
open Stacks.Deformation.AlgebraExtension
open Stacks.SheafOfModules (presentation presentationConormalSequence)

set_option backward.isDefEq.respectTransparency false
open PresheafOfModulesOfCommRing
/-- Transposing the inclusion square computes inclusion on sections. -/
theorem traceKernel_projected_inclusion
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {B R : Sheaf J CommRingCat.{u}} (g : B ⟶ R) :
    let F := ringedToposMorphismOfRingMap g
    let W := modulePullback B R F
    let adj := modulePullbackDirectImageAdjunction B R F
    ∀ {G X : SheafOfModules.{u} (ringCatSheaf B)} {U M : SheafOfModules.{u} (ringCatSheaf R)}
      (i : G ⟶ X) (b' : W.obj X ⟶ U) (i' : M ⟶ U)
      (w : G ⟶ (moduleDirectImage F).obj M),
      W.map i ≫ b' = ((adj.homEquiv _ _).symm w) ≫ i' →
      ∀ (L : Cᵒᵖ) (n : G.val.obj L),
        ((adj.homEquiv _ _ b').val.app L).hom ((i.val.app L).hom n) =
          (i'.val.app L).hom ((w.val.app L).hom n) := by
  intro F W adj G X U M i b' i' w hi L n
  have hi' : i ≫ adj.homEquiv _ _ b' = w ≫ (moduleDirectImage F).map i' := by
    rw [← adj.homEquiv_naturality_left, hi, adj.homEquiv_naturality_right,
      Equiv.apply_symm_apply]
  exact congrArg (fun z => (z.val.app L).hom n) hi'

/-- On restriction of scalars a module map gives an ordinary additive
function on sections carrying all differences to differences. -/
theorem traceKernel_section_difference
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {B R : Sheaf J CommRingCat.{u}} (g : B ⟶ R)
    {X : SheafOfModules.{u} (ringCatSheaf B)}
    {U : SheafOfModules.{u} (ringCatSheaf R)}
    (k : X ⟶ (moduleDirectImage (ringedToposMorphismOfRingMap g)).obj U) :
    ∃ k' : ∀ L : Cᵒᵖ, X.val.obj L →+ U.val.obj L,
      ∀ L x, (k.val.app L).hom x = k' L x := by
  obtain ⟨r, hr⟩ := traceKernel_direct_restrict_natural g
  let j := k ≫ r.inv.app U
  exact ⟨fun L => (j.val.app L).hom.toAddMonoidHom, fun L x => (hr U L ((k.val.app L).hom x)).symm⟩

/-- Algebra sections split the projected module extension, with differences
given by the image of the difference of the algebra sections. -/
theorem traceKernel_projected_splittings
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} {a : A ⟶ B}
    {G X : SheafOfModules.{u} (ringCatSheaf B)} (E : AlgebraExtension a G)
    (i : G ⟶ X) (q : X ⟶ (sheafDifferentialPair a).1)
    (D : ∀ L : Cᵒᵖ, E.extension.obj.obj L → X.val.obj L)
    (hD : ∀ (V : C) [HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
        [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
        [(J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})],
    let F := J.overPullback CommRingCat.{u} V
    ∀ (s : F.obj B ⟶ F.obj E.extension),
    s ≫ F.map E.reduction = 𝟙 _ → F.map a ≫ s = F.map E.algebraMap →
    ∃ l : (sheafDifferentialPair a).1.over V ⟶ X.over V,
      l ≫ q.over V = 𝟙 _ ∧
      ∀ (T : (Over V)ᵒᵖ) (x : B.obj.obj ((Over.forget V).op.obj T)),
        let L := (Over.forget V).op.obj T
        l.val.app T ((sheafDifferentialPair a).2.d x) = D L (s.hom.app T x) ∧
        ∀ (y : E.extension.obj.obj L) (m : G.val.obj L),
          @Sub.sub (E.extension.obj.obj L) _ y (s.hom.app T x) = E.incl m →
          D L y - D L (s.hom.app T x) = i.val.app L m) :
    ∀ {R : Sheaf J CommRingCat.{u}} {U Y M : SheafOfModules.{u} (ringCatSheaf R)}
      (i' : M ⟶ U) (q' : U ⟶ Y)
      (k : ∀ L : Cᵒᵖ, X.val.obj L →+ U.val.obj L)
      (w : ∀ L : Cᵒᵖ, G.val.obj L → M.val.obj L)
      (e : ∀ L : Cᵒᵖ, (sheafDifferentialPair a).1.val.obj L → Y.val.obj L),
      (∀ L n, k L (i.val.app L n) = i'.val.app L (w L n)) →
      (∀ (V : C) (l : (sheafDifferentialPair a).1.over V ⟶ X.over V), l ≫ q.over V = 𝟙 _ →
        ∃ t : Y.over V ⟶ U.over V, t ≫ q'.over V = 𝟙 _ ∧
          ∀ T : (Over V)ᵒᵖ, ∀ x : (sheafDifferentialPair a).1.val.obj ((Over.forget V).op.obj T),
            (t.val.app T).hom (e _ x) = k _ ((l.val.app T).hom x)) →
    ∃ D : ∀ L : Cᵒᵖ, E.extension.obj.obj L → U.val.obj L,
      ∀ (V : C) [HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
        [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
        [(J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})],
    let F := J.overPullback CommRingCat.{u} V
    ∀ (s : F.obj B ⟶ F.obj E.extension),
    s ≫ F.map E.reduction = 𝟙 _ → F.map a ≫ s = F.map E.algebraMap →
    ∃ t : Y.over V ⟶ U.over V, t ≫ q'.over V = 𝟙 _ ∧
      ∀ (T : (Over V)ᵒᵖ) (x : B.obj.obj ((Over.forget V).op.obj T)),
        let L := (Over.forget V).op.obj T
        (t.val.app T).hom (e L
          ((sheafDifferentialPair a).2.d x)) = D L (s.hom.app T x) ∧
        ∀ (y : E.extension.obj.obj L) (m : G.val.obj L),
          @Sub.sub (E.extension.obj.obj L) _ y (s.hom.app T x) = E.incl m →
          D L y - D L (s.hom.app T x) =
            (i'.val.app L).hom (w L m) := by
  intro R U Y M i' q' k w e hi ht
  refine ⟨fun L y => k L (D L y), ?_⟩
  intro V _ _ _ H s hr ha
  obtain ⟨l, hl, hv⟩ := hD V s hr ha
  obtain ⟨t, ht, ht'⟩ := ht V l hl
  refine ⟨t, ht, ?_⟩
  intro T x L
  refine ⟨(ht' T _).trans (congrArg (k L) (hv T x).1), ?_⟩
  intro y n hn
  exact (map_sub (k L) _ _).symm.trans ((congrArg (k L) ((hv T x).2 y n hn)).trans (hi L n))

end HodgeAtoms.Stack
