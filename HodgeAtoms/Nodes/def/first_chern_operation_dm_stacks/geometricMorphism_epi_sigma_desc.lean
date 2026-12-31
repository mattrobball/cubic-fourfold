module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

/-- A geometric morphism sends a jointly epimorphic family of representable
sheaves to the terminal sheaf to a jointly epimorphic family of inverse images. -/
@[blueprint "geometricMorphism_epi_sigma_desc"]
theorem geometricMorphism_epi_sigma_desc
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K)
    {I₀ : Type w} (X : I₀ → C)
    [HasCoproduct (fun j => (presheafToSheaf J (Type w)).obj (yoneda.obj (X j)))]
    (hX : Epi (Sigma.desc (fun j =>
      IsTerminal.from terminalIsTerminal
        ((presheafToSheaf J (Type w)).obj (yoneda.obj (X j))))))
    [HasCoproduct (fun j => f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (X j))))] :
    Epi (Sigma.desc (fun j =>
      IsTerminal.from terminalIsTerminal
        (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (X j)))))) := by
  let A : I₀ → Sheaf J (Type w) := fun j =>
    (presheafToSheaf J (Type w)).obj (yoneda.obj (X j))
  let p := Sigma.desc (fun j => IsTerminal.from terminalIsTerminal (A j))
  have hp : Epi (f.L.map p) := by
    letI : Functor.PreservesEpimorphisms f.L :=
      Functor.preservesEpimorphisms_of_adjunction f.adj
    letI : Epi p := hX
    exact Functor.map_epi f.L p
  letI : PreservesColimitsOfSize.{w, w} f.L :=
    f.adj.leftAdjoint_preservesColimits
  let e : f.L.obj (∐ A) ≅ ∐ fun j => f.L.obj (A j) :=
    PreservesCoproduct.iso f.L A
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : PreservesLimit (Functor.empty (Sheaf J (Type w))) f.L := inferInstance
  let v : f.L.obj (⊤_ (Sheaf J (Type w))) ⟶ ⊤_ (Sheaf K (Type w)) :=
    (PreservesTerminal.iso f.L).hom
  have hcomp : Epi (e.inv ≫ f.L.map p ≫ v) := by
    letI : Epi e.inv := inferInstance
    letI : Epi (f.L.map p) := hp
    letI : Epi v := inferInstance
    infer_instance
  have heq : e.inv ≫ f.L.map p ≫ v = Sigma.desc (fun j =>
      IsTerminal.from terminalIsTerminal (f.L.obj (A j))) := by
    apply terminalIsTerminal.hom_ext
  rw [← heq]
  exact hcomp

end HodgeAtoms.Stack
