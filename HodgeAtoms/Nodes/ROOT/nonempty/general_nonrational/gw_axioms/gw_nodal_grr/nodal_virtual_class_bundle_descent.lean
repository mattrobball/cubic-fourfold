module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_section_iso_glue
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_chart_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Lift any arrow to the base chart through the cone chart, using the
identification of the embedding over the centre. -/
theorem exists_coneChart_lift {C V Z : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom C V) (π : StackInGroupoids.Hom V Z)
    (p : StackInGroupoids.Hom C Z)
    (χ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := C.toSchPseudofunctor) (G := Z.toSchPseudofunctor)) (a.vcomp π) p)
    {T U : Scheme.{u}} {j : StackInGroupoids.Hom (schemeStack T) C}
    {q : T ⟶ U} {u : StackInGroupoids.Hom (schemeStack U) Z}
    (sq : IsTwoCartesian j (schemeStackMap q) p u) :
    ∃ l : (map π).obj ((map a).obj (schemePointObject j)) ⟶ schemePointObject u,
      l.base = q ∧ ∀ (z : C.toSchPseudofunctor.CoGrothendieck)
        (g : (map π).obj ((map a).obj z) ⟶ schemePointObject u),
        ∃ f : z ⟶ schemePointObject j, (map π).map ((map a).map f) ≫ l = g := by
  obtain ⟨k, hk, hterm⟩ := sq.exists_terminal_arrow
  let θ := coGrothendieckMapIso χ
  have hθ : (θ.hom.app (schemePointObject j)).base = 𝟙 T := by
    dsimp only [θ]
    rw [coGrothendieckMapIso_hom_app]
    rfl
  refine ⟨θ.hom.app (schemePointObject j) ≫ k, ?_, ?_⟩
  · exact (congrArg (fun m => m ≫ k.base) hθ).trans ((Category.id_comp k.base).trans hk)
  intro z g
  obtain ⟨f, hf, _⟩ := (terminal_arrow_iff k).1 hterm z (θ.inv.app z ≫ g)
  refine ⟨f, ?_⟩
  have aux : ∀ {F G : C.toSchPseudofunctor.CoGrothendieck ⥤ Z.toSchPseudofunctor.CoGrothendieck}
      (h : F = G), HEq (F.map f) (G.map f) := fun h => by subst h; rfl
  have hcomp : (map (a.vcomp π)).map f = (map π).map ((map a).map f) :=
    eq_of_heq (aux (Pseudofunctor.CoGrothendieck.map_comp_eq a π))
  erw [← hcomp, ← Category.assoc, θ.hom.naturality f, Category.assoc, hf,
    ← Category.assoc, θ.hom_inv_id_app, Category.id_comp]

/-- Assemble the two Cartesian squares from uniquely determined
isomorphisms on the universal test objects over a covering family. -/
theorem exists_bundleSquare_of_coneCharts
    {B : Scheme.{u}} {W W' : StackOver B} {hW : IsDeligneMumford W.X}
    {hW' : IsDeligneMumford W'.X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule W.X} {E' : StackFiniteLocallyFreeModule W'.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r E)
    (V' : AlgebraicVectorBundleTotalSpaceZeroSection W'.X hW' r E')
    (e : StackOver.Hom W W') (he : e.left.IsFiberwiseEquiv)
    {C C' : StackInGroupoids.{u}} (c : StackInGroupoids.Hom C C') (hc : c.IsFiberwiseEquiv)
    (a : StackInGroupoids.Hom C V.total) (a' : StackInGroupoids.Hom C' V'.total)
    (η : map a ⋙ map V.proj ⋙ map e.left ≅ map c ⋙ map a' ⋙ map V'.proj)
    (hη : ∀ x, (η.hom.app x).base = 𝟙 _)
    {I : Type*} (u : I → W.X.toSchPseudofunctor.CoGrothendieck)
    (hcov : ((forget W.X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology).CoversTop u)
    (href : ∀ (i j : I) (w : W.X.toSchPseudofunctor.CoGrothendieck)
      (g : w ⟶ u i) (g' : w ⟶ u j) (p : w.base),
      ∃ (v : W.X.toSchPseudofunctor.CoGrothendieck) (f : v ⟶ w) (k : I)
        (d : v ⟶ u k) (l : u k ⟶ u i) (l' : u k ⟶ u j),
        Etale f.base ∧ p ∈ Set.range f.base ∧ f ≫ g = d ≫ l ∧ f ≫ g' = d ≫ l')
    (charts : ∀ i, ∃ (y : C.toSchPseudofunctor.CoGrothendieck)
      (l : (map V.proj).obj ((map a).obj y) ⟶ u i)
      (ψ : E.pullback (u i) ≅ E'.pullback ((map e.left).obj (u i))),
      (∀ (z : C.toSchPseudofunctor.CoGrothendieck)
        (g : (map V.proj).obj ((map a).obj z) ⟶ u i),
        ∃ f : z ⟶ y, (map V.proj).map ((map a).map f) ≫ l = g) ∧
      (let t := (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        (η.hom.app y).op (V'.universal.1 (op ((map a').obj ((map c).obj y))))
       chartSectionTransfer e.left E E' l ψ.hom (V.universal.1 (op ((map a).obj y))) = t ∧
       ∀ φ : E.pullback (u i) ⟶ E'.pullback ((map e.left).obj (u i)),
         chartSectionTransfer e.left E E' l φ (V.universal.1 (op ((map a).obj y))) = t →
           φ = ψ.hom)) :
    ∃ b : StackOver.Hom (bundleTotalSpace hW V) (bundleTotalSpace hW' V'),
      IsTwoCartesian b.left V.proj V'.proj e.left ∧ IsTwoCartesian c a a' b.left := by
  choose y l ψ lift test using charts
  let F := E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let s := fun z => V.universal.1 (op ((map a).obj z))
  let t := fun z => F.map (η.hom.app z).op (V'.universal.1 (op ((map a').obj ((map c).obj z))))
  have ht {z z' : C.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ z') :
      F.map ((map e.left).map ((map V.proj).map ((map a).map f))).op (t z') = t z := by
    have comp {x y z : W'.X.toSchPseudofunctor.CoGrothendieck} (g : x ⟶ y) (h : y ⟶ z)
        (v : F.obj (op z)) : F.map g.op (F.map h.op v) = F.map (g ≫ h).op v := by
      rw [op_comp, CategoryTheory.Functor.map_comp]
      rfl
    change F.map ((map a ⋙ map V.proj ⋙ map e.left).map f).op
      (F.map (η.hom.app z').op _) = _
    erw [comp, η.hom.naturality f, ← comp]
    exact congrArg (F.map (η.hom.app z).op) (V'.universal.2 ((map a').map ((map c).map f)).op)
  obtain ⟨α, hα⟩ := exists_sectionIso_of_terminal_tests e.left E E' u hcov href ψ
    a V.proj y l lift s t (fun f => V.universal.2 ((map a).map f).op) (fun f => ht f)
    (fun i => (test i).1) (fun i => (test i).2)
  exact exists_bundleSquare_of_sectionIso V V' e he c hc a a' α η hη hα

/-- Comparison of the projected points of the two cone embeddings,
vertical over the underlying test scheme. -/
theorem exists_coneProjection_comparison {C C' V V' W W' : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom C V) (π : StackInGroupoids.Hom V W)
    (a' : StackInGroupoids.Hom C' V') (π' : StackInGroupoids.Hom V' W')
    (p : StackInGroupoids.Hom C W) (p' : StackInGroupoids.Hom C' W')
    (e : StackInGroupoids.Hom W W') (c : StackInGroupoids.Hom C C')
    (χ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := C.toSchPseudofunctor) (G := W.toSchPseudofunctor)) (a.vcomp π) p)
    (χ' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := C'.toSchPseudofunctor) (G := W'.toSchPseudofunctor)) (a'.vcomp π') p')
    (sq : IsTwoCartesian c p p' e) :
    ∃ η : map a ⋙ map π ⋙ map e ≅ map c ⋙ map a' ⋙ map π',
      ∀ x, (η.hom.app x).base = 𝟙 _ := by
  obtain ⟨σ⟩ := sq.twoCell
  refine ⟨Functor.isoWhiskerRight ((mapCompIso a π).symm ≪≫ coGrothendieckMapIso χ) (map e) ≪≫
    (mapCompIso p e).symm ≪≫ coGrothendieckMapIso σ.symm ≪≫ mapCompIso c p' ≪≫
    Functor.isoWhiskerLeft (map c) (coGrothendieckMapIso χ'.symm ≪≫ mapCompIso a' π'), ?_⟩
  intro x
  change (𝟙 x.base ≫ ((coGrothendieckMapIso χ).hom.app x).base) ≫ 𝟙 x.base ≫
    ((coGrothendieckMapIso σ.symm).hom.app x).base ≫ 𝟙 x.base ≫
    ((coGrothendieckMapIso χ'.symm).hom.app ((map c).obj x)).base ≫ 𝟙 x.base = 𝟙 x.base
  erw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app]
  change (𝟙 x.base ≫ 𝟙 x.base) ≫ 𝟙 x.base ≫ 𝟙 x.base ≫ 𝟙 x.base ≫
    𝟙 x.base ≫ 𝟙 x.base = 𝟙 x.base
  simp only [Category.id_comp]

end HodgeAtoms.Stack
