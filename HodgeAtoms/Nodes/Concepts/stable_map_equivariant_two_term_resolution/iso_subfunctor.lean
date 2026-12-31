module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.HomPresheaf
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over
import StacksFrontier.AlgebraicGeometry.Descent.ZariskiHomAmalgamation
import StacksFrontier.CategoryTheory.Sites.Descent.LocalEffectivity
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry
open Stacks.AlgebraicGeometry

namespace HodgeAtoms.Stack
variable {P : Scheme.{u}} (M N : P.Modules)

/-- Pulling back an isomorphism of pulled back modules gives an isomorphism. -/
theorem isIso_pullHom {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ P) (h : X ⟶ P) (w : f ≫ g = h)
    (φ : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N) (hφ : IsIso φ) :
    IsIso (C := X.Modules) (X := (Scheme.Modules.pullback h).obj M)
      (Y := (Scheme.Modules.pullback h).obj N)
      (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := modulePullbackPseudofunctor) φ f h h w w) := by
  rw [modulePullbackPseudofunctor_pullHom]
  infer_instance

/-- A morphism of pulled back modules is an isomorphism if its pullback is. -/
theorem isIso_pullback_map_of_pullHom {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ P) (h : X ⟶ P)
    (w : f ≫ g = h)
    (φ : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N)
    (hφ : IsIso (C := X.Modules) (X := (Scheme.Modules.pullback h).obj M)
      (Y := (Scheme.Modules.pullback h).obj N)
      (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := modulePullbackPseudofunctor) φ f h h w w)) :
    IsIso ((Scheme.Modules.pullback f).map φ) := by
  rw [modulePullbackPseudofunctor_pullHom] at hφ
  have h1 := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance hφ
  have h2 := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h2

/-- The isomorphisms between the pullbacks of two sheaves of modules, inside the presheaf of all
morphisms on the schemes over the base. -/
def isoSubfunctor : Subfunctor (modulePullbackPseudofunctor.presheafHom M N) where
  obj T := {φ | IsIso (C := T.unop.left.Modules)
    (X := (Scheme.Modules.pullback T.unop.hom).obj M)
    (Y := (Scheme.Modules.pullback T.unop.hom).obj N) φ}
  map {T T'} a φ hφ := isIso_pullHom M N a.unop.left T.unop.hom T'.unop.hom (Over.w a.unop) φ hφ

/-- A morphism belongs to the subfunctor exactly when it is an isomorphism. -/
theorem mem_isoSubfunctor_iff (T : Over P)
    (φ : (Scheme.Modules.pullback T.hom).obj M ⟶ (Scheme.Modules.pullback T.hom).obj N) :
    φ ∈ (isoSubfunctor M N).obj (op T) ↔ IsIso φ := Iff.rfl

/-- Restricting an isomorphism is pulling it back. -/
theorem isoSubfunctor_map_coe {T T' : Over P} (l : T' ⟶ T)
    (v : (isoSubfunctor M N).toFunctor.obj (op T)) :
    ((isoSubfunctor M N).toFunctor.map l.op v).1 =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := modulePullbackPseudofunctor) v.1 l.left
        T'.hom T'.hom (Over.w l) (Over.w l) := (rfl)

/-- The isomorphisms between the pullbacks of two sheaves of modules form a Zariski sheaf. -/
theorem isSheaf_isoSubfunctor :
    Presieve.IsSheaf (Scheme.zariskiTopology.over P) (isoSubfunctor M N).toFunctor := by
  refine (Subfunctor.isSheaf_iff _
    ((isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_presheafHom_zariski M N))).mpr ?_
  intro T φ hφ
  rw [GrothendieckTopology.mem_over_iff] at hφ
  obtain ⟨𝒰, h𝒰⟩ := Scheme.mem_grothendieckTopology_iff.mp hφ
  refine (mem_isoSubfunctor_iff M N T.unop φ).mpr ?_
  refine (Scheme.Modules.isIso_iff_of_isOpenCover_opensRange 𝒰.f
    (Scheme.OpenCover.isOpenCover_opensRange 𝒰) _).mpr fun i => ?_
  have h := (Sieve.overEquiv_iff _ _).mp (h𝒰 _ (𝒰.f i) (Presieve.ofArrows.mk i))
  exact isIso_pullback_map_of_pullHom M N (𝒰.f i) T.unop.hom (𝒰.f i ≫ T.unop.hom) rfl φ h

end HodgeAtoms.Stack
