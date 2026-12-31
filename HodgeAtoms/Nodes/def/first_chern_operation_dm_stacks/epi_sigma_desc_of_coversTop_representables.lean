module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.LocallyBijective

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

/-- A family covering the terminal object gives a jointly epimorphic family of
representable sheaves to the terminal sheaf. -/
@[blueprint "epi_sigma_desc_of_coversTop_representables"]
theorem epi_sigma_desc_of_coversTop_representables
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    {I : Type w} (Y : I → D)
    [HasCoproduct (fun i => (presheafToSheaf K (Type w)).obj (yoneda.obj (Y i)))]
    (hY : K.CoversTop Y) :
    Epi (Sigma.desc (fun i =>
      IsTerminal.from terminalIsTerminal
        ((presheafToSheaf K (Type w)).obj (yoneda.obj (Y i))))) := by
  have hsub : ∀ W : D, Subsingleton ((⊤_ Sheaf K (Type w)).obj.obj (op W)) := by
    intro W
    have hT := IsTerminal.isTerminalObj
      (sheafToPresheaf K (Type w) ⋙ (evaluation Dᵒᵖ (Type w)).obj (op W))
      (⊤_ Sheaf K (Type w)) terminalIsTerminal
    exact (Types.isTerminalEquivUnique _ hT).instSubsingleton
  have : Sheaf.IsLocallySurjective (Sigma.desc (fun i =>
      IsTerminal.from terminalIsTerminal
        ((presheafToSheaf K (Type w)).obj (yoneda.obj (Y i))))) := by
    refine ⟨fun {c} t => ?_⟩
    refine K.superset_covering ?_ (hY c)
    rintro Z g ⟨i, ⟨f⟩⟩
    refine ⟨(Sigma.ι (fun i => (presheafToSheaf K (Type w)).obj (yoneda.obj (Y i))) i).hom.app
        (op Z) ((toSheafify K (yoneda.obj (Y i))).app (op Z) f), ?_⟩
    exact (hsub Z).elim _ _
  infer_instance

end HodgeAtoms.Stack
