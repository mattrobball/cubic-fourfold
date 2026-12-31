module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projected_splittings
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
/-- Express the pullback of the local splitting using the additive
representatives of the two adjunction maps on sections. -/
theorem traceKernel_projected_split_values
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {B : Sheaf J CommRingCat.{u}} {X N : SheafOfModules.{u} (ringCatSheaf B)}
    (q : X ⟶ N) :
    ∀ {R : Sheaf J CommRingCat.{u}} (g : B ⟶ R),
    let F := ringedToposMorphismOfRingMap g
    let W := modulePullback B R F
    let adj := modulePullbackDirectImageAdjunction B R F
    ∀ {U Y : SheafOfModules.{u} (ringCatSheaf R)}
      (b' : W.obj X ⟶ U) (q' : U ⟶ Y)
      (e : W.obj N ≅ Y),
      b' ≫ q' = W.map q ≫ e.hom →
      ∀ (k : ∀ L : Cᵒᵖ, X.val.obj L →+ U.val.obj L)
        (e₀ : ∀ L : Cᵒᵖ, N.val.obj L →+ Y.val.obj L),
      (∀ L x, ((adj.homEquiv _ _ b').val.app L).hom x = k L x) →
      (∀ L x, ((adj.homEquiv _ _ e.hom).val.app L).hom x = e₀ L x) →
      ∀ (V : C) (l : N.over V ⟶ X.over V), l ≫ q.over V = 𝟙 _ →
        ∃ t : Y.over V ⟶ U.over V, t ≫ q'.over V = 𝟙 _ ∧
          ∀ T : (Over V)ᵒᵖ, ∀ x : N.val.obj ((Over.forget V).op.obj T),
            (t.val.app T).hom (e₀ _ x) = k _ ((l.val.app T).hom x) := by
  dsimp only
  intro R g U Y b' q' e hq k e₀ hk he V l hl
  refine (traceKernel_pullback_over_splitting g q b' q' e hq V l hl).elim fun t ht =>
    ⟨t,ht.1,?_⟩
  intro T x
  have hh := ht.2 T x
  rw [he, hk] at hh
  exact hh

/-- The projected square gives additive maps on sections, commuting
with ideal inclusions and carrying local splittings to local splittings. -/
theorem traceKernel_projected_section_maps
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {B : Sheaf J CommRingCat.{u}} {G X N : SheafOfModules.{u} (ringCatSheaf B)}
    (i : G ⟶ X) (q : X ⟶ N) :
    ∀ {R : Sheaf J CommRingCat.{u}} (g : B ⟶ R),
    let F := ringedToposMorphismOfRingMap g
    let W := modulePullback B R F
    let adj := modulePullbackDirectImageAdjunction B R F
    ∀ {U Y M : SheafOfModules.{u} (ringCatSheaf R)}
      (b' : W.obj X ⟶ U) (i' : M ⟶ U) (q' : U ⟶ Y)
      (e : W.obj N ≅ Y)
      (w : G ⟶ (moduleDirectImage F).obj M),
      W.map i ≫ b' = ((adj.homEquiv _ _).symm w) ≫ i' →
      b' ≫ q' = W.map q ≫ e.hom →
    ∃ (e₀ : ∀ L : Cᵒᵖ, N.val.obj L →+ Y.val.obj L)
      (w₀ : ∀ L : Cᵒᵖ, G.val.obj L →+ M.val.obj L),
      (∀ L x, ((adj.homEquiv _ _ e.hom).val.app L).hom x = e₀ L x) ∧
      (∀ L x, (w.val.app L).hom x = w₀ L x) ∧
    ∃ k : ∀ L : Cᵒᵖ, X.val.obj L →+ U.val.obj L,
      (∀ L n, k L (i.val.app L n) = i'.val.app L (w₀ L n)) ∧
      ∀ (V : C) (l : N.over V ⟶ X.over V), l ≫ q.over V = 𝟙 _ →
        ∃ t : Y.over V ⟶ U.over V, t ≫ q'.over V = 𝟙 _ ∧
          ∀ T : (Over V)ᵒᵖ, ∀ x : N.val.obj ((Over.forget V).op.obj T),
            (t.val.app T).hom (e₀ _ x) = k _ ((l.val.app T).hom x) := by
  refine fun {R} g {U Y M} b' i' q' e w hi hq => ?_
  refine (traceKernel_section_difference g ((modulePullbackDirectImageAdjunction B R (ringedToposMorphismOfRingMap g)).homEquiv _ _ b')).elim fun k hk =>
    (traceKernel_section_difference g ((modulePullbackDirectImageAdjunction B R (ringedToposMorphismOfRingMap g)).homEquiv _ _ e.hom)).elim fun e₀ he =>
    (traceKernel_section_difference g w).elim fun w₀ hw =>
    ⟨e₀,w₀,he,hw,k,?_,?_⟩
  · intro L n
    exact (hk L _).symm.trans ((traceKernel_projected_inclusion g i b' i' w hi L n).trans
      (congrArg (i'.val.app L).hom (hw L n)))
  · exact traceKernel_projected_split_values q g b' q' e hq k e₀ hk he

/-- Algebra sections split the projected module extension, with differences
given by the image of the difference of the algebra sections. -/
theorem traceKernel_projected_sections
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
    ∀ {R : Sheaf J CommRingCat.{u}} (g : B ⟶ R),
    let F := ringedToposMorphismOfRingMap g
    let W := modulePullback B R F
    let adj := modulePullbackDirectImageAdjunction B R F
    ∀ {U Y M : SheafOfModules.{u} (ringCatSheaf R)}
      (b' : W.obj X ⟶ U) (i' : M ⟶ U) (q' : U ⟶ Y)
      (e : W.obj (sheafDifferentialPair a).1 ≅ Y)
      (w : G ⟶ (moduleDirectImage F).obj M),
      W.map i ≫ b' = ((adj.homEquiv _ _).symm w) ≫ i' →
      b' ≫ q' = W.map q ≫ e.hom →
    ∃ (e₀ : ∀ L : Cᵒᵖ, (sheafDifferentialPair a).1.val.obj L →+ Y.val.obj L)
      (w₀ : ∀ L : Cᵒᵖ, G.val.obj L →+ M.val.obj L),
      (∀ L x, ((adj.homEquiv _ _ e.hom).val.app L).hom x = e₀ L x) ∧
      (∀ L x, (w.val.app L).hom x = w₀ L x) ∧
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
        (t.val.app T).hom (e₀ L
          ((sheafDifferentialPair a).2.d x)) = D L (s.hom.app T x) ∧
        ∀ (y : E.extension.obj.obj L) (m : G.val.obj L),
          @Sub.sub (E.extension.obj.obj L) _ y (s.hom.app T x) = E.incl m →
          D L y - D L (s.hom.app T x) =
            (i'.val.app L).hom (w₀ L m) := by
  refine fun {R} g {U Y M} b' i' q' e w hi hq => ?_
  have h := traceKernel_projected_section_maps i q g b' i' q' e w hi hq
  exact h.elim fun e₀ h => h.elim fun w₀ h => h.2.2.elim fun k hk =>
    ⟨e₀,w₀,h.1,h.2.1,traceKernel_projected_splittings E i q D hD i' q' k
      (fun L => w₀ L) (fun L => e₀ L) hk.1 hk.2⟩

end HodgeAtoms.Stack
