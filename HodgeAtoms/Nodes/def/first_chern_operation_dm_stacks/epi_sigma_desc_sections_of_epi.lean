module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.epi_sigma_desc_of_coversTop_representables

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

/-- The canonical map to the terminal sheaf from the coproduct, indexed by
triples (j, d, s) with s in G_j(d), of the K-sheafifications of the presheaves
represented by d is an epimorphism. -/
@[blueprint "epi_sigma_desc_sections_of_epi"]
theorem epi_sigma_desc_sections_of_epi
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    {I₀ : Type w} (G : I₀ → Sheaf K (Type w))
    [HasCoproduct G]
    (hG : Epi (Sigma.desc (fun j => IsTerminal.from terminalIsTerminal (G j))))
    [HasCoproduct (fun (i : Σ (j : I₀) (d : D), (G j).obj.obj (op d)) =>
      (presheafToSheaf K (Type w)).obj (yoneda.obj (i.2.1)))] :
    Epi (Sigma.desc (fun (i : Σ (j : I₀) (d : D), (G j).obj.obj (op d)) =>
      IsTerminal.from terminalIsTerminal
        ((presheafToSheaf K (Type w)).obj (yoneda.obj (i.2.1))))) := by
  let Y : (Σ (j : I₀) (d : D), (G j).obj.obj (op d)) → D := fun i => i.2.1
  have hY : K.CoversTop Y := by
    let cQ : Cocone ((Discrete.functor G) ⋙ sheafToPresheaf K (Type w)) :=
      colimit.cocone _
    have hcQ : IsColimit cQ := colimit.isColimit _
    let cS := Sheaf.sheafifyCocone cQ
    have hcS : IsColimit cS := Sheaf.isColimitSheafifyCocone cQ hcQ
    let e : cS.pt ≅ ∐ G := IsColimit.coconePointUniqueUpToIso hcS (colimit.isColimit _)
    let u : cQ.pt ⟶ (sheafToPresheaf K (Type w)).obj (∐ G) :=
      toSheafify K cQ.pt ≫ (sheafToPresheaf K (Type w)).map e.hom
    have h_to : Presheaf.IsLocallySurjective K (toSheafify K cQ.pt) := by
      infer_instance
    letI : IsIso ((sheafToPresheaf K (Type w)).map e.hom) :=
      Functor.map_isIso _ e.hom
    have h_map : Presheaf.IsLocallySurjective K
        ((sheafToPresheaf K (Type w)).map e.hom) := by infer_instance
    letI : Presheaf.IsLocallySurjective K (toSheafify K cQ.pt) := h_to
    letI : Presheaf.IsLocallySurjective K
        ((sheafToPresheaf K (Type w)).map e.hom) := h_map
    have hu : Presheaf.IsLocallySurjective K u := by
      dsimp [u]
      exact @Presheaf.isLocallySurjective_comp D _ K (Type w)
        _ _ _ _ _ _ _ _ _ _ h_to h_map
    let fG := Sigma.desc (fun j => IsTerminal.from terminalIsTerminal (G j))
    have hGsh : Sheaf.IsLocallySurjective fG :=
      (Sheaf.isLocallySurjective_iff_epi fG).2 hG
    have hGpre : Presheaf.IsLocallySurjective K
        ((sheafToPresheaf K (Type w)).map fG) :=
      (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff fG).2 hGsh
    intro X
    let hT := IsTerminal.isTerminalObj
      (sheafToPresheaf K (Type w) ⋙ (evaluation Dᵒᵖ (Type w)).obj (op X))
      (⊤_ Sheaf K (Type w)) terminalIsTerminal
    let t := (Types.isTerminalEquivUnique _ hT).default
    have hS := hGpre.imageSieve_mem t
    apply K.transitive hS (Sieve.ofObjects Y X)
    intro Z f hf
    rcases hf with ⟨s, _⟩
    apply K.superset_covering ?_ (hu.imageSieve_mem s)
    rintro W g ⟨q, _⟩
    obtain ⟨⟨j⟩, s, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation Dᵒᵖ (Type w)).obj (op W)) hcQ) q
    change Sieve.ofObjects Y X (g ≫ f)
    exact ⟨⟨j, W, s⟩, ⟨𝟙 W⟩⟩
  exact HodgeAtoms.Stack.epi_sigma_desc_of_coversTop_representables Y hY

end HodgeAtoms.Stack
