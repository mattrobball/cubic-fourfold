module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

/-- Representatives of the maps between images of complexes under localization. -/
abbrev LocalizedMaps {B X D : Type*} [Category* B] [Category* D]
    (H : X → PicardStackDiagram B) (h : ∀ K, (H K).Transition) (Q : X → D) :=
  ∀ {K L}, (Q K ⟶ Q L) → (H K).Hom (H L) (h K) (h L)



end HodgeAtoms.Stack.PicardStackDiagram
