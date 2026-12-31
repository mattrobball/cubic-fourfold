module
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_classifier
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.kernel_square
import HodgeAtoms.Nodes.def.section_elements_precomp.api
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
import all HodgeAtoms.Nodes.def.bundle_geometry_total_stack_geography
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import StacksFrontier.AlgebraicGeometry.Topologies.CartesianFlatAffineSiteWeakSerre
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
import all HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The chosen universal differs from the tautological coordinate by a natural
automorphism of the underlying set-valued presheaf preserving the zero section. -/
private theorem bundleUniversal_reparametrize {W : StackInGroupoids.{u}} {hW : IsDeligneMumford W}
    {r : ℕ} {A : StackFiniteLocallyFreeModule W}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W hW r A) :
    let P := A.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
    ∃ φ : P ≅ P, (∀ x, φ.hom.app x (0 : A.carrier.val.obj x) = (0 : A.carrier.val.obj x)) ∧
      ∀ x : V.total.toSchPseudofunctor.CoGrothendieck,
        φ.hom.app (op ((map V.proj).obj x)) x.fiber.fiber.down.as = V.universal.1 (op x) := by
  intro P
  let M := bundleSectionSheaf W A
  obtain ⟨v, hv, -, hz, hsec⟩ := cartesianBundleSectionStack_represents_explicit W M
  have hv' : (sectionElementsPrecomp (map V.proj).op P v).IsEquivalence := by
    rw [sectionElementsPrecomp_def]
    exact hv
  obtain ⟨φ, hφ⟩ := sectionElementsPrecomp_changeUniversal (map V.proj).op P v V.universal
    hv' V.represents
  refine ⟨φ, fun x => ?_, fun x => ?_⟩
  · have h := hφ (op ((map V.zero).obj x.unop))
    rw [hz, V.zero_universal] at h
    exact h
  · have h := hsec (Y := V.total) (𝟙 V.total.toSchPseudofunctor) x
    change v.1 (op x) = P.map (𝟙 (op ((map V.proj).obj x))) x.fiber.fiber.down.as at h
    rw [P.map_id] at h
    exact (congrArg (φ.hom.app _) h.symm).trans (hφ (op x))

local notation "Sec[" E "]" => ObjectProperty.FullSubcategory.obj (bundleSectionSheaf _ E) ⋙ CategoryTheory.forget AddCommGrpCat

private theorem bundleKernelSectionData {W : StackInGroupoids.{u}}
    (Q U A : StackFiniteLocallyFreeModule W)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier)
    (h : j ≫ p = 0) (hs : Limits.IsLimit (Limits.KernelFork.ofι j h))
    (g : Sec[U] ≅ Sec[U]) (v : Sec[A] ≅ Sec[A]) (d : Sec[Q] ≅ Sec[Q])
    (dz : ∀ x, d.hom.app x (0 : Q.carrier.val.obj x) = (0 : Q.carrier.val.obj x)) :
    ∃ (f : Sec[U] ⟶ Sec[A]) (q : Sec[A] ⟶ Sec[Q]),
      (∀ x (a : U.carrier.val.obj x), v.hom.app x (f.app x a) = j.val.app x (g.hom.app x a)) ∧
      (∀ x (a : A.carrier.val.obj x), d.hom.app x (q.app x a) = p.val.app x (v.hom.app x a)) ∧
      (∀ x, Function.Injective (f.app x)) ∧
      (∀ x (a : A.carrier.val.obj x), q.app x a = (0 : Q.carrier.val.obj x) → ∃ t, f.app x t = a) ∧
      ∀ x a, q.app x (f.app x a) = (0 : Q.carrier.val.obj x) := by
  let f := g.hom ≫ Functor.whiskerRight ((SheafOfModules.toSheaf _).map j).hom
    (CategoryTheory.forget AddCommGrpCat) ≫ v.inv
  let q := v.hom ≫ Functor.whiskerRight ((SheafOfModules.toSheaf _).map p).hom
    (CategoryTheory.forget AddCommGrpCat) ≫ d.inv
  have hf (x) (a : U.carrier.val.obj x) :
      v.hom.app x (f.app x a) = j.val.app x (g.hom.app x a) :=
    (v.app x).toEquiv.apply_symm_apply _
  have hq (x) (a : A.carrier.val.obj x) :
      d.hom.app x (q.app x a) = p.val.app x (v.hom.app x a) :=
    (d.app x).toEquiv.apply_symm_apply _
  have hq0 (x) (a : A.carrier.val.obj x) :
      q.app x a = (0 : Q.carrier.val.obj x) ↔ p.val.app x (v.hom.app x a) = 0 := by
    rw [← hq]
    exact ⟨fun e => (congrArg (d.hom.app x) e).trans (dz x),
      fun e => (d.app x).toEquiv.injective (e.trans (dz x).symm)⟩
  have hex (x) : Function.Exact (j.val.app x) (p.val.app x) :=
    Stacks.SheafOfModules.exact_app_of_isLimit hs x
  have : Mono j := Limits.mono_of_isLimit_fork hs
  refine ⟨f, q, hf, hq, ?_, ?_, ?_⟩
  · intro x a a' e
    apply (g.app x).toEquiv.injective
    apply Stacks.SheafOfModules.injective_app_of_mono j x
    exact (hf x a).symm.trans ((congrArg (v.hom.app x) e).trans (hf x a'))
  · intro x a ha
    obtain ⟨u, hu⟩ := (hex x _).mp ((hq0 x a).mp ha)
    obtain ⟨t, ht⟩ := (g.app x).toEquiv.surjective u
    refine ⟨t, (v.app x).toEquiv.injective ?_⟩
    exact (hf x t).trans ((congrArg (j.val.app x) ht).trans hu)
  · intro x a
    exact (hq0 x _).mpr ((hex x _).mpr ⟨_, (hf x a).symm⟩)

private theorem totalStackPresheafMap_coord {X : SchPseudofunctor.{u}}
    {F T : X.CoGrothendieckᵒᵖ ⥤ Type u} (f : F ⟶ T) (g : F ≅ F) (v : T ≅ T)
    (j : F ⟶ T)
    (s : ((map (totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F))).op ⋙ F).sections)
    (t : ((map (totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} T))).op ⋙ T).sections)
    (hs : ∀ x : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} F)).CoGrothendieck,
      g.hom.app (op ⟨x.base, x.fiber.base⟩) x.fiber.fiber.down.as = s.1 (op x))
    (ht : ∀ x : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} T)).CoGrothendieck,
      v.hom.app (op ⟨x.base, x.fiber.base⟩) x.fiber.fiber.down.as = t.1 (op x))
    (hf : ∀ x a, v.hom.app x (f.app x a) = j.app x (g.hom.app x a)) :
    let P := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)
    let R := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} T)
    (totalStackPresheafMap f).vcomp R = P ∧
    ∀ x : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} F)).CoGrothendieck,
      let y := (map (totalStackPresheafMap f)).obj x
      HEq (t.1 (op y)) (j.app (op ((map P).obj x)) (s.1 (op x))) := by
  intro P R
  refine ⟨totalStackPresheafLift_proj P T
    (fun y => f.app (op ⟨y.base, y.fiber.base⟩) y.fiber.fiber.down.as)
    (fun l => totalStackPresheafMap_natural f l), fun x => ?_⟩
  let y : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} T)).CoGrothendieck :=
    ⟨x.base, ⟨x.fiber.base, ULift.up (Discrete.mk (f.app (op ⟨x.base, x.fiber.base⟩)
      x.fiber.fiber.down.as))⟩⟩
  have hy : (map (totalStackPresheafMap f)).obj x = y :=
    congrArg (fun w => Pseudofunctor.CoGrothendieck.mk x.base w)
      (totalStackPresheafMap_app_obj f _ x.fiber)
  dsimp only
  rw [hy, ← ht y, ← hs x]
  exact heq_of_eq (hf (op ⟨x.base, x.fiber.base⟩) x.fiber.fiber.down.as)

private theorem bundleLinearRealization {B : Scheme.{u}} {W : StackOver B}
    (hW : IsSeparatedDMFiniteType W) {r c : ℕ} (U A : StackFiniteLocallyFreeModule W.X)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 c U)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r A)
    (j : U.carrier ⟶ A.carrier) (f : Sec[U] ⟶ Sec[A])
    (g : Sec[U] ≅ Sec[U]) (v : Sec[A] ≅ Sec[A])
    (hg : ∀ x : G.total.toSchPseudofunctor.CoGrothendieck,
      g.hom.app (op ((map G.proj).obj x)) x.fiber.fiber.down.as = G.universal.1 (op x))
    (hv : ∀ x : V.total.toSchPseudofunctor.CoGrothendieck,
      v.hom.app (op ((map V.proj).obj x)) x.fiber.fiber.down.as = V.universal.1 (op x))
    (hf : ∀ x (a : U.carrier.val.obj x), v.hom.app x (f.app x a) = j.val.app x (g.hom.app x a)) :
    ∃ i : StackOver.Hom (bundleTotalSpace hW.1 G) (bundleTotalSpace hW.1 V),
      i.left = totalStackPresheafMap f ∧ i.left.vcomp V.proj = G.proj ∧
      ∀ x : G.total.toSchPseudofunctor.CoGrothendieck,
        HEq (V.universal.1 (op ((map i.left).obj x)))
          (j.val.app (op ((map G.proj).obj x)) (G.universal.1 (op x))) := by
  let l : StackInGroupoids.Hom G.total V.total := totalStackPresheafMap f
  let t : Sec[U] ⟶ Sec[A] := Functor.whiskerRight ((SheafOfModules.toSheaf _).map j).hom
    (CategoryTheory.forget AddCommGrpCat)
  obtain ⟨hproj, hval⟩ := totalStackPresheafMap_coord f g v t G.universal V.universal hg hv hf
  have hw : l.vcomp V.proj = G.proj := hproj
  have hw' : l.vcomp (V.proj.vcomp W.toBase) = G.proj.vcomp W.toBase := by
    rw [← strongTrans_vcomp_assoc, hw]
  exact ⟨Over.homMk l hw', rfl, hw, hval⟩

/-- A kernel of bundle sheaves gives the inverse image of the zero section, with
both morphisms inducing the specified linear maps in universal coordinates. -/
theorem coneSpecialization_kernelMaps {B : Scheme.{u}} {W : StackOver B}
    (hW : IsSeparatedDMFiniteType W) {r c : ℕ}
    (Q U A : StackFiniteLocallyFreeModule W.X)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 c U)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 (r + c) A)
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r Q)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier)
    (h : j ≫ p = 0) (hs : Limits.IsLimit (Limits.KernelFork.ofι j h)) :
    ∃ (i : StackOver.Hom (bundleTotalSpace hW.1 G) (bundleTotalSpace hW.1 V))
      (b : StackOver.Hom (bundleTotalSpace hW.1 V) (bundleTotalSpace hW.1 D)),
      IsTwoCartesian G.proj i.left D.zero b.left ∧
      i.left.vcomp V.proj = G.proj ∧
      (∀ x : G.total.toSchPseudofunctor.CoGrothendieck,
        HEq (V.universal.1 (op ((map i.left).obj x)))
          (j.val.app (op ((map G.proj).obj x)) (G.universal.1 (op x)))) ∧
      b.left.vcomp D.proj = V.proj ∧
      ∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
        HEq (D.universal.1 (op ((map b.left).obj y)))
          (p.val.app (op ((map V.proj).obj y)) (V.universal.1 (op y))) := by
  obtain ⟨g, -, hg⟩ := bundleUniversal_reparametrize G
  obtain ⟨v, -, hv⟩ := bundleUniversal_reparametrize V
  obtain ⟨d, dz, hd⟩ := bundleUniversal_reparametrize D
  obtain ⟨f, q, hf, hq, hinj, hker, hzero⟩ := bundleKernelSectionData Q U A j p h hs g v d dz
  obtain ⟨i, hi, hip, hic⟩ := bundleLinearRealization hW U A G V j f g v hg hv hf
  obtain ⟨b, hb, hbp, hbc⟩ := bundleLinearRealization hW A Q V D p q v d hv hd hq
  refine ⟨i, b, ?_, hip, hic, hbp, hbc⟩
  rw [hi, hb]
  let T := (bundleSectionSheaf W.X Q).obj
  exact totalStackPresheafMap_kernel_square q f
    (fun y => (0 : T.obj (op y)))
    (fun l => (map_zero (T.map ((map (𝟙 W.X.toSchPseudofunctor)).map l).op).hom).symm)
    hinj hker hzero W.X.isGroupoid D.total.isGroupoid V.total.isGroupoid

end HodgeAtoms.Stack
